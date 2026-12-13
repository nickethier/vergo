"""Replay header updates and distinguish bad stores from translation errors."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, mutations

TARGETS = {"bucket-inc": "InBucket.IncSequence", "page-set-flags": "Page.SetFlags"}


def run(replay, source, scratch):
    sequence = "TestVergoSequenceUpdate"
    page = "TestVergoPageUpdates"
    mutations(replay, source, scratch, TARGETS, [
        ("equivalent", "bucket.go", "b.sequence++", "b.sequence = b.sequence + 1",
         None, sequence, None),
        ("double", "bucket.go", "b.sequence++", "b.sequence += 2",
         "bucket-inc", sequence, f"--- FAIL: {sequence}"),
        ("root", "bucket.go", "b.sequence++", "b.sequence++\n\tb.root = 0",
         "bucket-inc", sequence, f"--- FAIL: {sequence}"),
        ("count", "page.go", "p.flags = v", "p.count = v",
         "page-set-flags", page, f"--- FAIL: {page}"),
    ])


if __name__ == "__main__":
    main(run)
