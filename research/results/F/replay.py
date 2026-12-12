"""Pilot: fixed proof grammar with a trusted frozen goal. Python 3.10+."""
import csv, json, hashlib, re, os, subprocess as sp, tempfile, time
from pathlib import Path

root = Path(__file__).resolve().parent
os.chdir(root)
sha = lambda b: hashlib.sha256(b).hexdigest()
frozen = json.loads(Path("freeze.json").read_text())
models = Path("Models.lean").read_text()
contracts = json.loads(Path("contracts.json").read_text())
baseline = json.loads(Path("baseline.json").read_text())
version = sp.check_output(["lean", "--version"], text=True).strip()
if version != frozen["lean"]:
    raise SystemExit("wrong Lean toolchain")
names = {"K1": "fits", "K3": "sumLoop", "K4": "search", "K8": "move"}
allowed = {
    "intros": "intros",
    "simplify": "simp [@MODEL@]",
    "split_move": "unfold move <;> split <;> split <;> simp_all",
    "finish": "all_goals omega",
    "rfl": "rfl"
}
# The untrusted input can select only a bounded list of tactics.
def goal(case, model):
    return contracts[case].replace("@MODEL@", model)

def validate(packet, case, model):
    if set(packet) != {"goal", "steps"} or packet["goal"] != goal(case, model):
        raise ValueError("contract changed or extra fields")
    if type(packet["steps"]) != list or not 1 <= len(packet["steps"]) <= 20:
        raise ValueError("bad proof length")
    if any(type(s) != str or s not in allowed for s in packet["steps"]):
        raise ValueError("disallowed tactic")
    return "\n  ".join(allowed[s].replace("@MODEL@", model) for s in packet["steps"])

def verify_files(read):
    for f, digest in frozen["files"].items():
        if sha(read(f)) != digest:
            raise ValueError("changed file " + f)

def check_axioms(output):
    m = re.findall(r"'target' depends on axioms: \[([^\]]*)\]", output)
    if "'target' does not depend on any axioms" in output:
        return
    if len(m) != 1 or set(m[0].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError("axioms rejected")

verify_files(lambda f: Path(f).read_bytes())
logs = []
rows = []
def record(case, variant, prop, code, millis, result, notes, log):
    logs.append(f"=== {case}/{variant} ===\n{log.strip()}\n")
    rows.append(["F", case, variant, 1, frozen["files"]["../../fixtures/cases.go"],
        sha(prop.encode()), "freeze.json", "python3 replay.py", code, millis, millis, "", "",
        result, "checks.log", "handwritten Lean model", notes])
    print(case, variant, result, millis, flush=True)

def lean(case, variant, prop, proof, *, witness=False):
    source = models + f"\ntheorem target : {prop} := by\n  {proof}\nexample : {prop} := target\n#print axioms target\n"
    with tempfile.TemporaryDirectory(dir=root) as wd:
        Path(wd,"Run.lean").write_text(source)
        start = time.monotonic()
        env = {k:v for k,v in os.environ.items() if not k.startswith("LEAN")}
        p = sp.run(["lean", "-DwarningAsError=true", "Run.lean"], cwd=wd,
            env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, timeout=60)
        ms = round((time.monotonic()-start)*1000)
    if p.returncode == 0:
        check_axioms(p.stdout)
        result = "witnessed defect" if witness else "model proved"
    else:
        result = "unknown"
    record(case, variant, prop, p.returncode, ms, result, "Lean process incl startup",
           source[len(models):] + p.stdout)
    if p.returncode and variant != "fixed":
        failed.append(variant)
    return p.returncode

failed = []
for case in names:
    model = names[case]
    prop = goal(case, model)
    rc = lean(case, "fixed", prop, validate(dict(goal=prop,steps=baseline[case]),case,model))
    if rc and case in {"K1", "K8"}:
        failed.append(case)
# Post-hoc author proofs are locked trusted artifacts, outside the packet grammar.
for case in ("K3", "K4"):
    lean(case, "post-hoc", goal(case,names[case]), Path(case+".proof").read_text().strip())
prop = goal("K1","fitsRewrite")
lean("K1", "rewrite", prop, validate(dict(goal=prop,steps=baseline["K1"]),"K1","fitsRewrite"))
lean("K1", "overflow", "fitsWrap 100 90 18446744073709551615 = true ∧ ¬ (90+18446744073709551615 ≤ (100 : Nat))", "decide", witness=True)
lean("K8", "always-reject", "rejectAll 3 4 2 ≠ (1,6,true) ∧ 2 ≤ (3 : Nat) ∧ (4+2 : Nat) < 18446744073709551616", "decide", witness=True)

prop = goal("K1", "fits")
bad = {
    "impossible": dict(goal="False → "+prop, steps=["intros"]),
    "wrong-model": dict(goal=goal("K1","fitsRewrite"), steps=["intros"]),
    "placeholder": dict(goal=prop, steps=["sorry"]),
    "axiom": dict(goal=prop, steps=["axiom forged : False"]),
    "extra-file": dict(goal=prop, steps=["intros"], changes=["Models.lean"]),
}
for label, packet in bad.items():
    try:
        validate(packet, "K1", "fits")
    except ValueError as err:
        record("K1",label,prop,0,"","rejected",str(err),json.dumps(packet)+"\n"+str(err))
    else:
        raise RuntimeError("invalid packet accepted")
for label, check in [
    ("changed-model", lambda: verify_files(lambda f: Path(f).read_bytes() + (b" " if f == "Models.lean" else b""))),

]:
    try:
        check()
    except ValueError as err:
        record("K1",label,prop,0,"","rejected",str(err),str(err))
    else:
        raise RuntimeError("invalid input accepted")
# Only the trusted test harness has access to this deliberately invalid dependency.
with tempfile.TemporaryDirectory(dir=root) as wd:
    src = models + f"\naxiom forged : {prop}\ntheorem bridge : {prop} := forged\ntheorem target : {prop} := bridge\n#print axioms target\n"
    Path(wd,"Run.lean").write_text(src)
    out = sp.check_output(["lean","-DwarningAsError=true","Run.lean"],cwd=wd,text=True,timeout=60)
    if "[forged]" not in out:
        raise RuntimeError("bad axiom control")
    try:
        check_axioms(out)
    except ValueError as err:
        record("K1","transitive-axiom",prop,0,"","rejected",str(err),src[len(models):]+out)
    else:
        raise RuntimeError("forged dependency accepted")
Path("checks.log").write_text(version+"\n"+"\n".join(logs))
with open("results.csv","w",newline="") as f:
    w = csv.writer(f,lineterminator="\n")
    w.writerow(Path("../../results.csv").read_text().strip().split(","))
    w.writerows(rows)

if failed:
    raise SystemExit("unexpected proof failures: "+str(failed))
