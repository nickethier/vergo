"""Replay the metadata theorems with the same evidence checks as M8."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.m8.compose import replay

TARGETS = {
    "meta-persisted": ("Persisted", "Meta.IsFreelistPersisted"),
    "meta-set-freelist": ("SetFree", "Meta.SetFreelist"),
    "meta-freelist": ("Free", "Meta.Freelist"),
    "meta-set-root": ("Replace", "Meta.SetRootBucket"),
    "bucket-init": ("Bucket", "NewInBucket"),
    "meta-inc-txid": ("Inc", "Meta.IncTxid"),
    "meta-dec-txid": ("Dec", "Meta.DecTxid"),
    "meta-txid": ("Tx", "Meta.Txid"),
}
THEOREMS = ("freelistDecision", "rootReplacement", "transactionRoundTrip")

if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: compose.py VERGO_BINARY BBOLT_CHECKOUT")
    replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), TARGETS, THEOREMS,
           HERE / "composition.lean")
