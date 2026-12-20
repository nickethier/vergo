"""Sample a live causal monitor benchmark on Linux with Python 3.10+ and psutil.

    go test -c -o /tmp/trace.test ./pkg/trace
    python3 research/causal34d/measure.py /tmp/trace.test single two last

Omit the case names for the full (slow) suite. Each JSON line describes one
iteration in a fresh test process. ns/op and B/op come from Go. Wall time and
sampled peak RSS cover the whole process tree including fixture setup, Quint
and its evaluator, and the post-timer source size reconstruction. RSS sums can double-count shared pages and 10 ms polling
can miss short peaks. Run serially on an otherwise idle machine with a warm
Quint evaluator cache. These measurements do not establish a memory limit.
"""

import argparse
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time

import psutil


TRACE = Path(__file__).resolve().parents[2] / "pkg/trace"
CASES = ("single", "two", "two-short", "last", "three", "paired", "paired-short", "early")


def metrics(output, case):
    # Go also exits successfully for a skipped or unmatched benchmark.
    name = rf"BenchmarkCausalMonitor/{re.escape(case)}(?:-\d+)?"
    rows = [line.split() for line in output.splitlines() if re.match(name + r"\s", line)]
    if len(rows) != 1 or rows[0][1:2] != ["1"]:
        raise ValueError(f"expected one iteration of {case}:\n{output}")
    fields = rows[0][2:]
    result = {key: float(value) for value, key in zip(fields[::2], fields[1::2], strict=True)}
    if not {"ns/op", "B/op", "orders/op", "batches/op", "source-B/op"} <= result.keys():
        raise ValueError(f"missing benchmark metrics:\n{output}")
    return result


def measure(binary, case, timeout):
    command = [binary, "-test.run=^$", f"-test.bench=^BenchmarkCausalMonitor$/^{case}$",
               "-test.benchtime=1x", "-test.benchmem", "-test.timeout=0"]
    with tempfile.TemporaryFile(mode="w+") as stream:
        start = time.monotonic()
        proc = psutil.Popen(command, cwd=TRACE, start_new_session=True,
                            env=dict(os.environ, VERGO_REQUIRE_QUINT="1"),
                            stdout=stream, stderr=subprocess.STDOUT)
        peak = 0
        try:
            while proc.poll() is None:
                if time.monotonic() - start >= timeout:
                    raise TimeoutError(f"{case} exceeded {timeout}s")
                rss = 0
                try:
                    tree = [proc] + proc.children(recursive=True)
                except psutil.NoSuchProcess:
                    break  # The benchmark exited between poll and children.
                for child in tree:
                    try:
                        rss += child.memory_info().rss
                    except psutil.NoSuchProcess:
                        pass
                peak = max(peak, rss)
                time.sleep(0.01)
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
        elapsed = time.monotonic() - start
        stream.seek(0)
        output = stream.read()
        if proc.returncode or not peak:
            raise RuntimeError(f"{case} exited {proc.returncode}, peak RSS {peak}:\n{output}")
        return dict(case=case, wall_seconds=round(elapsed, 3),
                    sampled_mib=round(peak / (1 << 20), 1), **metrics(output, case))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("binary", type=Path, help="compiled pkg/trace test binary")
    parser.add_argument("cases", nargs="*", help=", ".join(CASES))
    parser.add_argument("--timeout", type=int, default=900, help="seconds per case")
    args = parser.parse_args()
    if args.timeout < 1 or set(args.cases) - set(CASES):
        parser.error("expected a positive timeout and known cases")
    binary = args.binary.resolve(strict=True)
    for case in args.cases or CASES:
        print(json.dumps(measure(binary, case, args.timeout)), flush=True)


if __name__ == "__main__":
    main()
