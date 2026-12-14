"""Prove observations across fresh length, comparison and exchange models."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.m8.compose import replay

TARGETS = {
    "pgids-len": ("Size", "Pgids.Len"),
    "pgids-less": ("Earlier", "Pgids.Less"),
    "pgids-swap": ("Exchange", "Pgids.Swap"),
}
THEOREMS = ("swapPreservesLength", "swapTwice", "comparisonAfterSwap")

if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: compose.py VERGO_BINARY BBOLT_CHECKOUT")
    replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), TARGETS, THEOREMS,
           HERE / "composition.lean")
