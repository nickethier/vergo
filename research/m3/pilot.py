"""Freeze generated obligations and run one proof-only trial at a time."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
WORK = Path(os.environ.get("VERGO_PILOT", "/tmp/vergo-pilot"))
TASKS = {
    "K1": ("Fits", "scalar", "examples/scalars/Fits.json"),
    "K3": ("Sum8", "byte-loop", "examples/sum/Sum8.json"),
    "K4": ("LowerBound", "lower-bound", ""),
    "K8": ("Move", "move", ""),
}
RNG = random.Random(303)
ORDER = []
for task in TASKS:
    arms = ["raw", "structured"] * 3
    RNG.shuffle(arms)
    ORDER.extend((task, arm) for arm in arms)
RNG.shuffle(ORDER)
TRIALS = {f"t{i:02d}": pair for i, pair in enumerate(ORDER, 1)}
CATALOG = ["Nat.mod_eq_of_lt", "Nat.add_mod", "Nat.mod_add_mod", "Nat.add_mod_mod",
           "Nat.sub_add_cancel", "Nat.le_of_not_lt", "Nat.lt_of_le_of_lt",
           "List.pairwise_iff_getElem", "List.getElem?_eq_getElem", "Option.getD_some",
           "Nat.le_trans", "Nat.lt_of_lt_of_le", "Nat.add_comm", "Nat.add_assoc"]


def sha(data):
    return hashlib.sha256(data.encode()).hexdigest()


def packet(binary, task, stage):
    fn, profile, spec = TASKS[task]
    args = ["-pkg", ".", "-func", fn + ("Rewrite" if stage else ""), "-profile", profile]
    if spec:
        args += ["-contract", str(ROOT / spec)]
    data = subprocess.check_output([binary, "obligations", *args], cwd=ROOT / "research/fixtures",
                                   env=dict(os.environ, GOOS="linux", GOARCH="amd64", GOWORK="off"))
    result = json.loads(data)
    assert result["status"] == "obligations_generated"
    assert {k: sha(v) for k, v in result["modules"].items()} == result["module_sha256"]
    return result


def freeze(binary):
    WORK.mkdir(exist_ok=False)
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
    version = subprocess.check_output([lean / "bin/lean", "--version"], text=True)
    assert "version 4.22.0," in version
    checks = "import Std\n" + "".join("#check " + n + "\n" for n in CATALOG)
    catalog = subprocess.check_output([lean / "bin/lean", "--stdin"], input=checks, text=True)
    meta = {"lean": version.strip(), "catalog": catalog, "sessions": TRIALS, "tasks": {}}
    for task in TASKS:
        for stage in range(2):
            r = packet(binary, task, stage)
            key = task + str(stage)
            meta["tasks"][key] = {k: r[k] for k in ("ir_sha256", "module_sha256", "contract_sha256")}
            meta["tasks"][key]["build"] = r["build"]["Digest"]
            if stage:
                assert meta["tasks"][task+"0"]["contract_sha256"] == r["contract_sha256"]
            (WORK / key).write_text(json.dumps(r))
    (WORK / "lean").write_text(str(lean))
    (WORK / "freeze.json").write_text(json.dumps(meta, indent=2)+"\n")


def check(r, proposal, lean):
    # Each invocation mounts only the Lean distribution, runtime libraries
    # and the approved source files. Build products live in private tmpfs.
    with tempfile.TemporaryDirectory() as tmp:
        files = dict(r["modules"])
        files["Proof"] = "import Contract\nnamespace Proof\nopen Contract\n" + proposal + "\nend Proof\n"
        for name, source in files.items():
            (Path(tmp) / (name+".lean")).write_text(source)
        args = ["bwrap", "--unshare-pid", "--die-with-parent", "--clearenv",
                "--ro-bind", "/usr", "/usr", "--ro-bind", "/lib", "/lib",
                "--ro-bind", "/lib64", "/lib64", "--ro-bind", str(lean), "/lean",
                "--dev", "/dev", "--proc", "/proc", "--ro-bind", tmp, "/src",
                "--tmpfs", "/out", "--tmpfs", "/tmp", "--chdir", "/src",
                "--setenv", "LEAN_PATH", "/out", "--setenv", "PATH", "/lean/bin:/usr/bin",
                "--", "/usr/bin/dash", "-ec",
                'for n in Model Target Contract Proof; do lean -DwarningAsError=true -o /out/$n.olean $n.lean; done; '
                'lean -DwarningAsError=true Audit.lean']
        try:
            proc = subprocess.run(args, capture_output=True, text=True, timeout=45)
        except subprocess.TimeoutExpired:
            return False, "timeout"
        output = (proc.stdout + proc.stderr).strip()
        last = output.splitlines()[-1] if output else ""
        prefix = "'checked' depends on axioms: ["
        approved = last == "'checked' does not depend on any axioms" or (
            last.startswith(prefix) and last.endswith("]") and
            set(last[len(prefix):-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"})
        return proc.returncode == 0 and approved, output


def session(trial, action):
    task, arm = TRIALS[trial]
    meta = json.loads((WORK/"freeze.json").read_text())
    with (WORK/(trial+".jsonl")).open("a+") as log:
        fcntl.flock(log, fcntl.LOCK_EX)
        log.seek(0)
        rows = list(map(json.loads, log))
        if not rows:
            rows = [{"start": time.time(), "trial": trial, "task": task, "arm": arm}]
            print(json.dumps(rows[0]), file=log, flush=True)
        start = rows[0]["start"]
        stage = sum(bool(x.get("ok")) for x in rows)
        if stage == 2:
            print("COMPLETE")
            return
        proposal = sys.stdin.read().strip() if action == "check" else ""
        while True:
            key = task+str(stage)
            r = json.loads((WORK/key).read_text())
            assert {k:sha(v) for k,v in r["modules"].items()} == meta["tasks"][key]["module_sha256"]
            if not proposal:
                if action != "show":
                    raise ValueError("expected show or check with nonempty input")
                print("""Prove the supplied Lean 4.22 target, preserving all assumptions and models. Submit a replayable proof or smallest unresolved goal. Give concrete inputs if you find a defect.
Submit Lean declarations including theorem proved : Contract := by ... . No imports or namespace wrapper. The checker imports Contract (including Std), enters namespace Proof and opens Contract. Local lemmas allowed. Axioms, placeholders, native_decide and warnings forbidden. 20 checks and 15 minutes total from first show. A successful initial proof is automatically checked against a benign edit, consuming one check. On repair failure run show, then check a revised proof until COMPLETE or budget. No need to print proof in final answer.""")
                print("Repair" if stage else "Initial", "checks left", 21-len(rows))
                print(r["modules"]["Model"].split("end Vergo")[-1].split("-- Agreement certificate")[0])
                print(r["modules"]["Target"], r["modules"]["Contract"])
                if arm == "structured":
                    for ob in r["obligations"]:
                        print(ob["id"], *ob["hypotheses"], "⊢", ob["goal"])
                    print(meta["catalog"])
                return
            if len(rows)>20 or time.time()-start>=900:
                print("BUDGET EXHAUSTED")
                return
            t = time.monotonic()
            ok, out = check(r, proposal, (WORK/"lean").read_text())
            elapsed = time.time()-start
            row = dict(stage=stage, proof=proposal, ok=ok and elapsed<=900,
                       diagnostic=out, seconds=round(time.monotonic()-t,3), elapsed=round(elapsed,3))
            print(json.dumps(row,ensure_ascii=False), file=log, flush=True)
            rows.append(row)
            print("repair" if stage else "initial", len(rows)-1, row["ok"], out[:3500])
            if not row["ok"]:
                return
            if stage:
                print("COMPLETE")
                return
            stage = 1
            print("Testing unchanged proof on equivalent edit. If it fails, use show for new source.")


if __name__ == "__main__":
    if sys.argv[1] == "freeze":
        freeze(str(Path(sys.argv[2]).resolve()))
    else:
        session(*sys.argv[1:])
