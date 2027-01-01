"""Replay only the reviewed RuleInverse and RuleWithdrawNeverNegative captures."""
import json
import os
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns as clock

here = Path(__file__).resolve().parent
subprocess.run(["lean", "-o", "Modules.olean", "Modules.lean"], cwd=here, check=True)
def start(project):
    t = clock()
    p = subprocess.Popen(["lean", "--run", here/"Run.lean"], cwd=project,
        env=dict(os.environ, LEAN_PATH=".:"+str(here)), text=True,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    if p.stdout.readline() != "READY\n":
        raise RuntimeError("startup failed")
    return p, clock()-t

def stop(p):
    p.stdin.close()
    if p.wait(timeout=30):
        raise RuntimeError(("worker exit",p.returncode))

def trial(project, mode, worker, phase, name):
    p, launch = worker if worker else start(project)
    t = clock()
    print(name, file=p.stdin, flush=True)
    lines = []
    for line in p.stdout:
        if line.strip() in ("PASS", "FAIL"):
            break
        lines.append(line)
    else:
        raise RuntimeError("worker ended early")
    elapsed = clock()-t
    if not worker:
        stop(p)
    ok = line.strip() == "PASS"
    if ok == (name == "Quick"):
        raise RuntimeError((name, lines))
    if name == "Quick" and "vergo: no automatic proof" not in "".join(lines):
        raise RuntimeError(("unexpected failure", lines))
    if name == "Audit":
        audit = "".join(lines).strip()
        if not audit.startswith("'checked' depends on axioms: [") or not audit.endswith("]"):
            raise RuntimeError(audit)
        if set(audit.split("[")[1][:-1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError(audit)
    print(json.dumps(dict(case=project.name, mode=mode, phase=phase, module=name,
        launch_ns=launch, wall_ns=elapsed, ok=ok)),flush=True)

for folder in sys.argv[1:]:
    project = Path(folder).resolve()
    names = ["Model","Target","Contract"]
    if project.name.endswith("RuleWithdrawNeverNegative"):
        names.append("Quick")
    names += ["Proof","Audit"]
    for i, phase in enumerate(["cold","warm1","warm2"]):
        for mode in (["fresh","reuse"] if i%2 == 0 else ["reuse","fresh"]):
            if mode=="reuse":
                p, launch = start(project)
            try:
                for name in names:
                    worker = None if mode=="fresh" else (p,launch)
                    trial(project,mode,worker,phase,name)
                    if worker:
                        launch=0
            finally:
                if mode=="reuse":
                    stop(p)
