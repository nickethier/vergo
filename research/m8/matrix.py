"""Compare bbolt scans, proof reports and receipts to the M7 baseline."""

import json
from pathlib import Path
import sys

if __package__:
    from .compose import PACKAGE, require
else:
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


def check(folder, *, baseline=Path(__file__).with_name("m7-models.json"), additions=NEW,
          writes=NEW, previous=20, excluded=(), domains=None):
    pins = json.loads(baseline.read_bytes())
    count = previous + len(additions)
    matrix = {}
    for command in ("verify", "status"):
        report = result(folder / f"{command}.json", command)
        rows = report["checks"]
        checks = {(c["platform"], c["function"]): c for c in rows}
        require(len(rows) == len(checks) == report["passed"] == report["required"] == 2 * count,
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
        expected = set(pins[arch]) | additions
        require(len(expected) == count and {(PACKAGE, name) for name in expected} <= candidates,
                f"{arch}: missing selectors")
        blocked = {s["selector"] for p in scan["packages"] if p["package"] == PACKAGE
                   for s in p["symbols"] if s["status"] == "blocked"}
        require(set(excluded) <= blocked, f"{arch}: missing exclusion {set(excluded) - blocked}")
        for name in expected:
            report = checks["linux/" + arch, name]["report"]
            if name in additions:
                key = domains[name] if domains is not None else (
                    "writable_receiver" if name in writes else "read_only_receiver")
                require(report["model_assumptions"].get(key),
                        f"missing domain for {name}")
            else:
                require(report["module_sha256"]["Model"] == pins[arch][name],
                        f"{arch}: baseline model changed for {name}")
        print(f"linux/{arch}: {previous} unchanged models, {len(additions)} new proofs, {len(candidates)-count} extra candidates")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: matrix.py REPORT_DIRECTORY")
    check(Path(sys.argv[1]))
