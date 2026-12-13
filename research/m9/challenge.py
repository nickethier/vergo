"""Challenge nested metadata proofs on isolated bbolt copies."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, mutations

TARGETS = {"meta-persisted": "Meta.IsFreelistPersisted",
           "meta-inc-txid": "Meta.IncTxid", "meta-set-root": "Meta.SetRootBucket"}
PREDICATE = "return m.freelist != PgidNoFreelist"


def run(replay, source, scratch):
    cases = [
        ("equivalent", PREDICATE, "return !(m.freelist == PgidNoFreelist)", None),
        ("sentinel", PREDICATE, "return m.freelist != 0", "meta-persisted"),
        ("increment", "m.txid += 1", "m.txid += 2", "meta-inc-txid"),
        ("root", "m.root = b\n", "m.root = b\n\tm.checksum = 0\n", "meta-set-root"),
    ]
    mutations(replay, source, scratch, TARGETS, [
        (label, "meta.go", old, new, target, "TestVergoMetaBaseline",
         TARGETS[target].split(".")[1] + " at 0x0" if target else None)
        for label, old, new, target in cases
    ])


if __name__ == "__main__":
    main(run)
