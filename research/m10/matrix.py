"""Bind the Pgids matrix to all 108 historical M9 models."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.m8.matrix import check

DOMAINS = {"Pgids.Len": "slice_read", "Pgids.Less": "slice_read", "Pgids.Swap": "slice_write"}

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: matrix.py REPORT_DIRECTORY")
    check(Path(sys.argv[1]), baseline=HERE / "m9-models.json", previous=54,
          additions=set(DOMAINS), domains=DOMAINS,
          excluded={"Pgids.Merge", "Pages.Len", "Pages.Less", "Pages.Swap"})
