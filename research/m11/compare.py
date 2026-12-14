"""Compare the composition fixture with the two-width Milestone 10 baseline."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURE = "./testdata/composition"
PACKAGE = "github.com/nickethier/vergo/testdata/composition"
WIDTHS = {"386": 32, "amd64": 64}


def run(binary, arch, *args, cwd=ROOT):
    output = subprocess.check_output([binary, *args], cwd=cwd,
                                     env=dict(os.environ, GOOS="linux", GOARCH=arch, GOWORK="off"))
    return json.loads(output)


def scan(binary, arch):
    report = run(binary, arch, "scan", "--json", FIXTURE)
    if report["status"] != "ok" or report["result"]["stats"]["load_errors"]:
        sys.exit(f"linux/{arch}: scan failed")
    package, = report["result"]["packages"]
    if package["package"] != PACKAGE or package["int_bits"] != WIDTHS[arch]:
        sys.exit(f"linux/{arch}: unexpected package or word width")
    rows = {}
    for symbol in package["symbols"]:
        name = symbol["selector"]
        if name in rows or symbol["status"] not in ("candidate", "blocked"):
            sys.exit(f"linux/{arch}: duplicate or invalid probe {name}")
        if symbol["status"] == "candidate":
            rows[name] = None
        else:
            rows[name] = {k: symbol["blocker"][k] for k in ("code", "message")}
    return rows


def hashes(binary, arch, name):
    report = run(binary, arch, "obligations", "-pkg", FIXTURE, "-func", name,
                 "-profile", "auto", "-contract", HERE / f"{name}.lean")
    if (report["status"] != "obligations_generated" or report["int_bits"] != WIDTHS[arch]
            or report["function"] != name or report["package"] != PACKAGE):
        sys.exit(f"linux/{arch}: unexpected obligations for {name}")
    return {"model": report["module_sha256"]["Model"],
            "interface": report["render_interfaces_sha256"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--historical", action="store_true", help="require exact M10 classifications")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    pins = json.loads((HERE / "baseline.json").read_text())
    if hashlib.sha256((ROOT / FIXTURE / "probes.go").read_bytes()).hexdigest() != pins["fixture_sha256"]:
        sys.exit("composition fixture changed")
    failed = False
    for arch in WIDTHS:
        rows = scan(binary, arch)
        known = pins["candidates"][arch]
        blocked = pins["blockers"]
        if (len(rows) != 12 or len(known) != 2 or len(blocked) != 10
                or rows.keys() != known.keys() | blocked.keys()):
            sys.exit(f"linux/{arch}: unexpected selector inventory {sorted(rows)}")
        for name, actual in sorted(rows.items()):
            label = f"linux/{arch} {name}"
            if name in known:
                if actual is not None:
                    print(label, "REGRESSION", actual["message"])
                    failed = True
                elif hashes(binary, arch, name) != known[name]:
                    print(label, "model or interface drift")
                    failed = True
            elif actual is None:
                print(label, "new candidate")
                failed |= args.historical
            elif actual != blocked[name]:
                print(label, "changed blocker", actual["code"], actual["message"])
                failed |= args.historical
        count = sum(row is None for row in rows.values())
        failed |= not args.historical and count != len(rows)
        print(f"linux/{arch}: {count} candidates, {len(rows) - count} blocked")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
