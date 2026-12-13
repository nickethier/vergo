"""Replay header updates and distinguish bad stores from translation errors."""

from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m7"))
from challenge import ARCHES, COMMON, PLATFORMS, Replay, proof_inputs, replace_once, require


def run(binary, source, scratch):
    replay = Replay(binary, None)
    base = scratch / "baseline"
    shutil.copytree(source, base, ignore=shutil.ignore_patterns(".git", ".vergo"))
    frozen = proof_inputs(base)
    targets = ("bucket-inc", "page-set-flags")
    expected = {(method, platform) for method in ("InBucket.IncSequence", "Page.SetFlags")
                for platform in PLATFORMS}

    def prove(module, label):
        checks = replay.module_checks(module, label, "verify", *targets)
        require(checks.keys() == expected and all(
            c["freshness"] == "fresh" and c["property"] == "model_proved"
            and c["translation"] == "translation_validated" for c in checks.values()),
            f"{label}: incomplete proof matrix")
        return checks

    baseline = prove(base, "baseline")
    for label, file, old, new, method, test in [
        ("equivalent", "bucket.go", "b.sequence++", "b.sequence = b.sequence + 1",
         None, "TestVergoSequenceUpdate"),
        ("double", "bucket.go", "b.sequence++", "b.sequence += 2",
         "InBucket.IncSequence", "TestVergoSequenceUpdate"),
        ("root", "bucket.go", "b.sequence++", "b.sequence++\n\tb.root = 0",
         "InBucket.IncSequence", "TestVergoSequenceUpdate"),
        ("count", "page.go", "p.flags = v", "p.count = v",
         "Page.SetFlags", "TestVergoPageUpdates"),
    ]:
        module = scratch / label
        shutil.copytree(base, module)
        replace_once(module / COMMON / file, old, new)
        for arch in ARCHES:
            output = replay.run(module, f"{label}-{arch}",
                                ["go", "test", "-count=1", "-run", f"^{test}$", "./internal/common"],
                                arch=arch, success=method is None)
            if method:
                require(f"--- FAIL: {test}" in output, f"{label}: missing native failure")
        if method:
            replay.regression(module, label, baseline, {method})
        else:
            prove(module, label)
        require(proof_inputs(module) == frozen, f"{label}: proof inputs changed")
        print(f"Passed {label}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: challenge.py VERGO_BINARY BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as temp:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
