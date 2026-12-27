"""Measure the two fenced models on Linux with Python 3 and psutil.

Run serially with no other Apalache server. This optional experiment emits
JSON lines for the comparison guide. Only completed safety checks are timed
as passes. A timeout is an inconclusive measurement and exits nonzero.
"""

import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

import psutil


FENCED = Path(__file__).resolve().parents[2] / "examples/distributed/fenced"
MODELS = {"issuer": "abstract/issuer.qnt", "fenced": "verify/fenced.qnt"}


def measure(binary, model, depth, invariant, timeout):
    spec = FENCED / MODELS[model]
    command = [
        binary, "model", "verify", "--json", "-spec", str(spec), "-module", model,
        "-max-steps", str(depth), "-invariant", invariant,
    ]
    with tempfile.TemporaryDirectory() as work:
        # Keep expected counterexamples and interrupted solver files private.
        output = Path(work) / "result.json"
        env = dict(os.environ, TMPDIR=work)
        peak = 0
        start = time.monotonic()
        timed_out = False
        with output.open("w") as stream:
            proc = psutil.Popen(command, cwd=work, env=env, stdout=stream,
                                stderr=subprocess.DEVNULL, start_new_session=True)
            try:
                while proc.poll() is None:
                    if time.monotonic() - start >= timeout:
                        timed_out = True
                        break
                    rss = 0
                    for child in [proc] + proc.children(recursive=True):
                        try:
                            rss += child.memory_info().rss
                        except psutil.NoSuchProcess:
                            pass
                    peak = max(peak, rss)
                    time.sleep(0.1)
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
        row = dict(model=model, depth=depth, invariant=invariant,
                   seconds=round(time.monotonic() - start, 2),
                   sampled_mib=round(peak / (1 << 20), 1))
        if timed_out:
            return dict(row, status="timeout")
        result = json.loads(output.read_text())
        if (result["action"] != "model_verify" or result["module"] != model
                or result["invariant"] != invariant or result["spec"] != str(spec)
                or result["domain"]["max_steps"] != depth):
            raise ValueError(f"unexpected model or bound for {command}")
        row.update(status=result["status"], engine=result["engine"],
                   spec_sha256=result["spec_sha256"])
        if invariant == "safe":
            if proc.returncode != 0 or row["status"] != "checked_bounded":
                raise RuntimeError(result)
        else:
            if proc.returncode != 1 or row["status"] != "refuted":
                raise RuntimeError(result)
            row["witness_step"] = result["counterexample"]["step"]
            if not 0 < row["witness_step"] <= depth:
                raise ValueError(row)
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vergo", type=Path, help="path to a built Vergo executable")
    parser.add_argument("--timeout", type=int, default=180, help="seconds per run")
    args = parser.parse_args()
    if args.timeout < 1:
        parser.error("timeout must be positive")
    incomplete = False
    for model, depth, invariant in [
        ("issuer", 9, "safe"), ("issuer", 9, "noTwoGrants"),
        ("issuer", 9, "noStaleRejection"), ("fenced", 5, "safe"),
        ("issuer", 5, "safe"), ("fenced", 9, "safe"),
    ]:
        row = measure(args.vergo.resolve(strict=True), model, depth, invariant, args.timeout)
        print(json.dumps(row), flush=True)
        incomplete |= row["status"] == "timeout"
    return int(incomplete)


if __name__ == "__main__":
    raise SystemExit(main())
