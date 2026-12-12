"""Re-extract frozen Go programs, rerun fixed tactics and check all accepted edits."""
import csv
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
    freeze = json.loads((HERE / "freeze.json").read_text())
    # The historical freeze stays intact. Only Move serialized the old Pool
    # type. Pin its schema-bearing IR while keeping every Lean module frozen.
    freeze["tasks"]["K80"]["ir_sha256"] = "46f97fc561cae23ee925d4bb62057f7190d1dc4ba67ac0a1e4dcdcfcb713dad8"
    freeze["tasks"]["K81"]["ir_sha256"] = "5e98e9e9b62173369060d0d9f5a7cf3100fe12aaf4f57e0f6f624511af1c56e0"
    require(freeze["lean"] == subprocess.check_output(["lean", "--version"], text=True).strip(), "Lean changed")
    env = dict(os.environ, GOOS="linux", GOARCH="amd64", GOWORK="off")
    for key, target in freeze["tasks"].items():
        r = packet(binary, key[:2], int(key[2]))
        for field in ("ir_sha256", "contract_sha256", "module_sha256"):
            require(r[field] == target[field], f"{key}: {field} changed")
        require(r["build"]["Digest"] == target["build"], f"{key}: build changed")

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
                ok, duration = run(task, row["stage"], row["proof"])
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
