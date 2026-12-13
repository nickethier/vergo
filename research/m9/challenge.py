"""Challenge nested metadata proofs on isolated bbolt copies."""

from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m7"))
from challenge import ARCHES, COMMON, PLATFORMS, Replay, proof_inputs, replace_once, require

TARGETS = {"meta-persisted": "Meta.IsFreelistPersisted",
           "meta-inc-txid": "Meta.IncTxid", "meta-set-root": "Meta.SetRootBucket"}
PREDICATE = "return m.freelist != PgidNoFreelist"


def run(binary, source, scratch):
    replay = Replay(binary, None)
    base = scratch / "baseline"
    shutil.copytree(source, base, ignore=shutil.ignore_patterns(".git", ".vergo"))
    frozen = proof_inputs(base)

    def prove(module, label):
        checks = replay.module_checks(module, label, "verify", *TARGETS)
        require(checks.keys() == {(fn, p) for fn in TARGETS.values() for p in PLATFORMS}
                and all(c["translation"] == "translation_validated" and c["freshness"] == "fresh"
                        and c["property"] == "model_proved" for c in checks.values()),
                f"{label}: expected six successful checks")
        return checks

    baseline = prove(base, "baseline")
    for label, old, new, target in [
        ("equivalent", PREDICATE, "return !(m.freelist == PgidNoFreelist)", None),
        ("sentinel", PREDICATE, "return m.freelist != 0", "meta-persisted"),
        ("increment", "m.txid += 1", "m.txid += 2", "meta-inc-txid"),
        ("root", "m.root = b\n", "m.root = b\n\tm.checksum = 0\n", "meta-set-root"),
    ]:
        module = scratch / label
        shutil.copytree(base, module)
        replace_once(module / COMMON / "meta.go", old, new)
        for arch in ARCHES:
            output = replay.run(module, f"{label}-{arch}",
                                ["go", "test", "-count=1", "-run", "^TestVergoMetaBaseline$",
                                 "./internal/common"], arch=arch, success=target is None)
            if target:
                witness = TARGETS[target].split(".")[1] + " at 0x0"
                require(witness in output, f"{label}: missing native witness {witness}")
            else:
                require("no tests to run" not in output, "missing native test")
        if target:
            replay.regression(module, label, baseline, {TARGETS[target]})
        else:
            prove(module, label)
        require(proof_inputs(module) == frozen, f"{label}: proof inputs changed")
        print(f"Passed {label}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: challenge.py VERGO_BINARY BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as temp:
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
