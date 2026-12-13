"""Show that even a re-proved getter can break an unchanged composition."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, getter
from research.m8.compose import HERE, TARGETS


def run(replay, source, scratch):
    getter(replay, source, scratch, TARGETS, HERE / "composition.lean",
           target="bucket-root", change=("bucket.go", "return b.root\n", "return b.root + 1\n"),
           test="TestVergoBucketHeader", witness="--- FAIL: TestVergoBucketHeader",
           contract=("      root\n", "      root + 1\n"))


if __name__ == "__main__":
    main(run)
