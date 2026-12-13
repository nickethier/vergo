"""Compare bbolt scans, proof reports and receipts to the M7 baseline."""

import json
from pathlib import Path
import sys

from compose import PACKAGE, require

NEW = {f"{receiver}.{method}" for receiver, methods in {
    "InBucket": ["SetRootPage", "SetInSequence", "IncSequence"],
    "Page": ["SetId", "SetFlags", "SetCount", "SetOverflow"],
    "branchPageElement": ["SetPos", "SetKsize", "SetPgid"],
    "leafPageElement": ["SetFlags", "SetPos", "SetKsize", "SetVsize"],
}.items() for method in methods}


def result(path, command):
    obj = json.loads(path.read_bytes())
    require(obj["status"] == "ok" and obj["command"] == command, f"invalid report {path}")
    return obj["result"]


def check(folder):
    pins = json.loads(Path(__file__).with_name("m7-models.json").read_bytes())
    matrix = {}
    for command in ("verify", "status"):
        report = result(folder / f"{command}.json", command)
        rows = report["checks"]
        checks = {(c["platform"], c["function"]): c for c in rows}
        require(len(rows) == len(checks) == report["passed"] == report["required"] == 68,
                f"{command}: incomplete or duplicate checks")
        for key, c in checks.items():
            require(c["package"] == PACKAGE and c["translation"] == "translation_validated"
                    and c["property"] == "model_proved" and c["freshness"] == "fresh",
                    f"{command}: unproved or stale {key}")
        matrix[command] = (report["manifest_sha256"], {k: c["report"]["module_sha256"]
                                                     for k, c in checks.items()})
    require(matrix["verify"] == matrix["status"], "receipt and proof modules differ")
    for arch in ("386", "amd64"):
        scan = result(folder / f"scan-{arch}.json", "scan")
        require(scan["stats"]["load_errors"] == 0, "package loading failed")
        candidates = {(p["package"], s["selector"]) for p in scan["packages"]
                      for s in p.get("symbols", []) if s["status"] == "candidate"}
        expected = set(pins[arch]) | NEW
        require(len(expected) == 34 and {(PACKAGE, name) for name in expected} <= candidates,
                f"{arch}: missing selectors")
        for name in expected:
            report = checks["linux/" + arch, name]["report"]
            if name in NEW:
                require(report["model_assumptions"].get("writable_receiver"),
                        f"missing domain for {name}")
            else:
                require(report["module_sha256"]["Model"] == pins[arch][name],
                        f"{arch}: M7 model changed for {name}")
        print(f"linux/{arch}: 20 unchanged models, 14 update proofs, {len(candidates)-34} extra candidates")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: matrix.py REPORT_DIRECTORY")
    check(Path(sys.argv[1]))
