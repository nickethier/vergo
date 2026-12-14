"""Distinguish unsupported edits from failures of frozen contracts."""
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, native, prove
from research.m7.challenge import ARCHES, COMMON, PACKAGE, proof_inputs, replace_once, require
from research.m10.baseline import CASES
from research.m10.compose import TARGETS

BLOCKERS = {"capacity": "unsupported builtin: cap", "signed": "unsupported conversion",
            "early-write": "unchecked slice index after first write"}


def run(replay, source, scratch):
    base = scratch / "baseline"
    shutil.copytree(source, base, ignore=shutil.ignore_patterns(".git", ".vergo"))
    frozen = proof_inputs(base)
    targets = {key: method for key, (_, method) in TARGETS.items()}
    baseline = prove(replay, base, "baseline", targets)
    for label, method, old, new, witness in CASES:
        module = scratch / label
        shutil.copytree(base, module)
        replace_once(module / COMMON / "page.go", old, new)
        native(replay, module, label, "TestVergoPgidsBaseline", witness)
        if label in BLOCKERS:
            replay.stale(module, label, baseline, {method})
            for arch in ARCHES:
                result = replay.json(module, label, "emit", "-pkg", PACKAGE, "-func", method,
                                     "-profile", "auto", arch=arch, success=False)
                require(result["status"] == "unsupported" and BLOCKERS[label] in result["error"]
                        and "page.go:" in result["error"], f"{label}/{arch}: unexpected blocker")
        elif witness:
            replay.regression(module, label, baseline, {method})
        else:
            prove(replay, module, label, targets)
        require(proof_inputs(module) == frozen, f"{label}: proof inputs changed")
        print(f"Passed {label}", flush=True)


if __name__ == "__main__":
    main(run)
