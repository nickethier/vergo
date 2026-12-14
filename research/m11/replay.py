"""Verify 24 probe checks and four independent uses of the Inc contract and proof."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from compare import FIXTURE, HERE, PACKAGE, ROOT, WIDTHS, run

PROBES = ("Count", "Zero", "At", "Read", "Pair", "Mask", "Narrow", "Sum", "Word", "Split", "Flip", "Inc")
LEDGER = "github.com/nickethier/vergo/ledger"
REUSE = ("Balances.Credit", "Deposit")


def prepare(module):
    shutil.copy(ROOT / "go.mod", module)
    shutil.copytree(ROOT / FIXTURE, module / FIXTURE)
    shutil.copytree(HERE / "testdata/ledger", module / "ledger")
    lines = ["version: 1", "platforms: [linux/amd64, linux/386]", "targets:"]
    for name in PROBES:
        for suffix in (".lean", "Proof.lean"):
            shutil.copy(HERE / (name + suffix), module)
    for package, names in ((PACKAGE, PROBES), (LEDGER, REUSE)):
        for name in names:
            source = name if package == PACKAGE else "Inc"
            target = name.lower().replace(".", "-")
            lines.extend([f"  - name: {target}", f"    package: {package}",
                          f"    func: {name}", f"    contract: {source}.lean",
                          f"    proof: {source}Proof.lean"])
    (module / "vergo.yaml").write_text("\n".join(lines) + "\n")


def replay(binary, module):
    prepare(module)
    expected = {(package, name, "linux/" + arch)
                for package, names in ((PACKAGE, PROBES), (LEDGER, REUSE))
                for name in names for arch in WIDTHS}
    for command in ("verify", "status"):
        try:
            report = run(binary, "amd64", command, "--json", cwd=module)
        except subprocess.CalledProcessError as exc:
            for row in json.loads(exc.output).get("result", {}).get("checks", []):
                if row.get("error"):
                    print(row["target"], row["platform"], row["error"], file=sys.stderr)
            raise
        rows = report["result"]["checks"]
        if (report["status"] != "ok" or len(rows) != len(expected)
                or {(c["package"], c["function"], c["platform"]) for c in rows} != expected
                or any(c["property"] != "model_proved" or c["translation"] != "translation_validated"
                       or c["freshness"] != "fresh" for c in rows)):
            sys.exit(f"{command}: incomplete or stale composition checks")
        print(f"{command}: {len(PROBES)*len(WIDTHS)} fresh probe checks, "
              f"{len(REUSE)*len(WIDTHS)} fresh Inc reuse checks", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: replay.py VERGO_BINARY")
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
