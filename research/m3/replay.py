"""Re-extract frozen Go programs, rerun fixed tactics and check all accepted edits."""
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from pilot import HERE, ROOT, TASKS, TRIALS, packet

FIXED = """theorem proved : Contract := by
  unfold Contract
  intros
  simp [implementation]
  split <;> simp_all <;> omega"""

def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(binary, out):
    # Bind the reviewed migrations to the immutable pilot, including its old digests.
    original = (HERE / "freeze.json").read_bytes()
    pins = json.loads((HERE / "replay-pins.json").read_text())
    require(hashlib.sha256(original).hexdigest() == pins["freeze_sha256"], "pilot freeze changed")
    freeze = json.loads(original)
    for key, target in freeze["tasks"].items():
        target["module_sha256"]["Model"] = pins["model_sha256"][key]
        for field in ("ir_sha256", "contract_sha256"):
            target[field] = pins[field].get(key, target[field])
    require(freeze["lean"] == subprocess.check_output(["lean", "--version"], text=True).strip(), "Lean changed")
    env = dict(os.environ, GOOS="linux", GOARCH="amd64", GOWORK="off")
    drift = []
    for key, target in freeze["tasks"].items():
        r = packet(binary, key[:2], int(key[2]))
        drift += [f"{key}: {field} changed" for field in ("ir_sha256", "contract_sha256", "module_sha256")
                  if r[field] != target[field]]
        if r["build"]["Digest"] != target["build"]:
            drift.append(f"{key}: build changed")
    require(not drift, "; ".join(drift))

    def run(task, stage, proposal):
        key = task + str(stage)
        target = freeze["tasks"][key]
        fn, profile, spec = TASKS[task]
        args = [binary, "check", "-func", fn + ("Rewrite" if stage else ""), "-profile", profile]
        if spec:
            args += ["-contract", str(ROOT / spec)]
        with tempfile.TemporaryDirectory() as d:
            proof = Path(d) / "Trial.lean"
            proof.write_text("import Contract\n" + proposal + "\n")
            start = time.monotonic()
            proc = subprocess.run(args + ["-proof", str(proof)], stdout=subprocess.PIPE,
                                  cwd=ROOT/"research/fixtures", env=env)
            duration = round(time.monotonic()-start, 3)
        r = json.loads(proc.stdout)
        require(r["build"]["Digest"] == target["build"] and r["ir_sha256"] == target["ir_sha256"], key)
        for module, digest in target["module_sha256"].items():
            require(r["module_sha256"][module] == digest, f"{key}: {module} changed")
        if proc.returncode:
            require(r["status"] == "unknown" and "Proof.lean:" in r["diagnostics"], r.get("error"))
        return r["status"] == "model_proved" and proc.returncode == 0, duration

    writer = csv.writer(out)
    writer.writerow(["session", "task", "arm", "initial_ok", "edited_ok", "unchanged_ok",
                     "initial_checks", "edit_checks", "initial_s", "edit_s", "total_s",
                     "initial_replay_s", "edit_replay_s", "tokens", "cost_usd"])
    for task in TASKS:
        ok, seconds = run(task, 0, FIXED)
        writer.writerow(["fixed", task, "fixed", int(ok), "", "", 1, "", "", "", "", seconds, "", "", ""])
    for trial, (task, arm) in TRIALS.items():
        path = HERE / "trials" / (trial+".jsonl")
        header, *rows = map(json.loads, path.read_text().splitlines())
        require([task, arm] == freeze["sessions"][trial] == [header["task"],header["arm"]], trial)
        require(header["trial"] == trial and 0 < len(rows) <= 20, trial)
        wins = []
        for row in rows:
            require(row["stage"] == len(wins) and len(wins) < 2, trial)
            if row["ok"]:
                require(row["elapsed"] <= 900, trial)
                proof = row["proof"]
                # The trial record keeps the submitted text. Only a reviewed edit is applied here.
                edit = pins["proof_migrations"].get(trial)
                if edit and edit["stage"] == row["stage"]:
                    require(proof.count(edit["old"]) == 1, f"{trial}: proof migration does not apply")
                    proof = proof.replace(edit["old"], edit["new"])
                ok, duration = run(task, row["stage"], proof)
                require(ok, f"{trial} failed independent replay")
                wins.append(duration)
        first = [r for r in rows if not r["stage"]]
        repair = rows[len(first):]
        if repair:
            require(first[-1]["proof"] == repair[0]["proof"], "missing unchanged replay")
        writer.writerow([trial,task,arm,int(bool(wins)),int(len(wins)==2),
                         int(repair[0]["ok"]) if repair else "",len(first),len(repair),
                         first[-1]["elapsed"],round(rows[-1]["elapsed"]-first[-1]["elapsed"],3),
                         rows[-1]["elapsed"],*(wins + [""]*(2-len(wins))),"",""])
        out.flush()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"vergo")
        subprocess.run(["go", "build", "-o", exe, "./cmd/vergo"], cwd=ROOT, check=True)
        replay(exe, sys.stdout)
