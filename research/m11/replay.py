"""Run the current composition contracts without replacing the repository manifest."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from compare import FIXTURE, HERE, PACKAGE, ROOT, WIDTHS, run

TARGETS = ("Count", "Zero", "At", "Read")


def replay(binary, module):
    shutil.copy(ROOT / "go.mod", module)
    shutil.copytree(ROOT / FIXTURE, module / FIXTURE)
    lines = ["version: 1", "platforms: [linux/amd64, linux/386]", "targets:"]
    for name in TARGETS:
        for suffix in (".lean", "Proof.lean"):
            shutil.copy(HERE / (name + suffix), module)
        lines.extend([f"  - name: {name.lower()}", f"    package: {PACKAGE}",
                      f"    func: {name}", f"    contract: {name}.lean",
                      f"    proof: {name}Proof.lean"])
    (module / "vergo.yaml").write_text("\n".join(lines) + "\n")
    expected = {(name, "linux/" + arch) for name in TARGETS for arch in WIDTHS}
    for command in ("verify", "status"):
        report = run(binary, "amd64", command, "--json", cwd=module)
        rows = report["result"]["checks"]
        if (report["status"] != "ok" or len(rows) != len(expected)
                or {(c["function"], c["platform"]) for c in rows} != expected
                or any(c["package"] != PACKAGE or c["property"] != "model_proved"
                       or c["translation"] != "translation_validated" or c["freshness"] != "fresh"
                       for c in rows)):
            sys.exit(f"{command}: incomplete or stale composition checks")
        print(f"{command}: {len(rows)} fresh checks")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: replay.py VERGO_BINARY")
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(sys.argv[1]).resolve(strict=True), Path(tmp))
