"""Compare actual Go archive text and caller behavior with and without MC2."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
MODES = {
    "optimized": ([], ""),
    "noinline": ([], "-l"),
    "debug": ([], "-N -l"),
    "coverage": (["-cover"], ""),
    "race": (["-race"], ""),
}
# Extract the bodies from the selected toolchain instead of maintaining forks.
CONTROL = [
    ("encoding/binary/binary.go", "(littleEndian) PutUint64", "len(b) >= 8", "b != nil"),
    ("encoding/binary/varint.go", "Uvarint", "len(buf) > 0", "buf != nil"),
    ("slices/slices.go", "Compact[", "len(s) > 0", "s != nil"),
]
CALLERS = """
func CallPutUint64(b []byte, n uint64) { littleEndian{}.PutUint64(b,n) }
func CallUvarint(b []byte) (uint64,int) { return Uvarint(b) }
func CallCompact(s []int) []int { return Compact(s) }
func CallRemaining(n,m uint64) uint64 { return Remaining(n,m) }
"""
TEST = """package probe
import "testing"
var number uint64
var count int
func TestAllocations(t *testing.T) {
    for i, f := range []func(){
        func(){ var b [8]byte; littleEndian{}.PutUint64(b[:],number); count=int(b[0]) },
        func(){ number,count=Uvarint([]byte{128,1}) },
        func(){ count=len(Compact([]int{1,1,2})) },
        func(){ number=Remaining(8,1) },
        func(){ var b [8]byte; CallPutUint64(b[:],number); count=int(b[0]) },
        func(){ number,count=CallUvarint([]byte{128,1}) },
        func(){ count=len(CallCompact([]int{1,1,2})) },
        func(){ number=CallRemaining(8,1) },
    } {
        t.Logf("alloc %d %.0f", i, testing.AllocsPerRun(1000,f))
    }
}
"""


def source(goroot, guarded):
    code = "package probe\n"
    if guarded:
        code += 'import "github.com/nickethier/vergo/pkg/contract"\n'
    code += "type littleEndian struct{}\nconst MaxVarintLen64 = 10\n"
    funcs = []
    for path, name, requires, ensures in CONTROL:
        contents = (goroot / "src" / path).read_text()
        start = contents.index("func " + name)
        funcs.append((contents[start:contents.index("\n}", start)+2], requires, ensures))
    funcs.append(("func Remaining(limit,used uint64) (result uint64) {\n return limit-used\n}",
                  "used <= limit", "result == limit-used"))
    for body, requires, ensures in funcs:
        if guarded:
            body = body.replace("{\n", """{
    if contract.Spec {
        var c contract.C
        c.Requires(%s)
        c.Ensures(%s)
    }
""" % (requires, ensures), 1)
        code += body + "\n"
    return code + CALLERS


def go(*args, arch=None):
    env = dict(os.environ, GOWORK="off", GOFLAGS="")
    if arch:
        env.update(GOARCH=arch)
    p = subprocess.run(["go", *args], env=env, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout + p.stderr


def disassembly():
    # Archive PCs, absolute jump renderings and source positions can move.
    # Preserve instruction bytes AND relocation kinds, offsets and targets.
    code = {}
    dump = go("tool", "objdump", "probe.a")
    if "github.com/nickethier/vergo/pkg/contract." in dump:
        raise RuntimeError("marker reference in object text")
    for block in dump.split("TEXT probe.")[1:]:
        header, *lines = block.strip().splitlines()
        name = header.split("(SB)")[0]
        if name == "init" or name.startswith("(*littleEndian)"):
            continue
        code[name] = [(line.split()[2], re.findall(r'\[\d+:\d+\]R_.*', line))
                      for line in lines if line.strip()]
    expected = {"Remaining", "Uvarint", "littleEndian.PutUint64", "CallRemaining",
                "CallPutUint64", "CallUvarint", "CallCompact"}
    if not expected.issubset(code) or not any(n.startswith("Compact[go.shape") for n in code):
        raise RuntimeError(f"missing symbol in {list(code)}")
    if not all(code.values()):
        raise RuntimeError("empty disassembly")
    return code


def measure(arch, host, flags, gc):
    diag = go("build", "-o", "probe.a", *flags, "-gcflags=probe=-m=2 " + gc, ".", arch=arch)
    inline, escape = [], []
    for line in diag.splitlines():
        if not line.startswith("./probe.go:"):
            continue
        msg = re.sub(r'\./probe.go:\d+:\d+:? ?', '', line)
        if re.match(r'can(not)? inline |inlining call to ', msg):
            inline.append(msg.split(" as: ")[0])
        elif re.search(r'escapes?|leak|moved to heap', msg):
            escape.append(msg)
    if not escape or (not gc and not inline):
        raise RuntimeError("missing compiler diagnostics\n" + diag)
    alloc = []
    if arch == host:
        output = go("test", "-count=1", "-v", *flags, "-gcflags=probe=" + gc, ".")
        alloc = re.findall(r'alloc (\d+) (\d+)', output)
        if len(alloc) != 8:
            raise RuntimeError(output)
    return disassembly(), sorted(inline), sorted(escape), alloc


def run():
    host, goroot, version = go("env", "GOHOSTARCH", "GOROOT", "GOVERSION").splitlines()
    print(version, go("env", "GOOS").strip(), host)
    Path("go.mod").write_text(f"""module probe

go 1.26.0
require github.com/nickethier/vergo/pkg v0.0.0
replace github.com/nickethier/vergo/pkg => "{ROOT}/pkg"
""")
    Path("probe_test.go").write_text(TEST)
    changed_behavior = False
    for arch in dict.fromkeys([host, "arm64"]):
        for mode, (flags, gc) in MODES.items():
            if arch != host and mode == "race":
                continue
            pair = []
            for guarded in (False, True):
                Path("probe.go").write_text(source(Path(goroot), guarded))
                pair.append(measure(arch, host, flags, gc))
            (a, i, e, m), (b, j, f, n) = pair
            changed = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
            print(arch, mode, "text changes:", changed, "inline equal:", i == j,
                  "escape equal:", e == f, "allocs:", [int(v) for _,v in m], "->",
                  [int(v) for _,v in n], flush=True)
            if mode == "coverage":
                for code in (a, b):
                    refs = [str(code[name]).count("goCover_")
                            for name in ("Remaining", "CallRemaining")]
                    print("coverage references (Remaining, CallRemaining)", refs)
            elif changed:
                changed_behavior = True
            if i != j or e != f or m != n:
                changed_behavior = True
            if i != j or mode == "optimized":
                print("inline control:", i)
            if i != j:
                print("inline guarded:", j)
            if e != f:
                print("escape control:", e, "guarded:", f)
    if changed_behavior:
        raise SystemExit("guard changed code generation outside coverage or changed diagnostics/allocations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        run()
