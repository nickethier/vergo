"""Compare M9 evidence with all 68 checked M8 models."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.m8.matrix import check

FIELDS = ("Magic", "Version", "PageSize", "Flags", "Freelist", "Pgid", "Txid", "Checksum")
READS = {"Meta." + name for name in (*FIELDS, "IsFreelistPersisted")}
WRITES = {"Meta.Set" + name for name in (*FIELDS, "RootBucket")} | {"Meta.IncTxid", "Meta.DecTxid"}
BLOCKED = {"Meta." + name for name in ("Write", "Copy", "Validate", "RootBucket", "Sum64", "Print")}

if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: matrix.py REPORT_DIRECTORY")
    check(Path(sys.argv[1]), baseline=HERE / "m8-models.json", additions=READS | WRITES,
          writes=WRITES, previous=34, excluded=BLOCKED)
