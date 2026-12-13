"""Check that a changed metadata getter invalidates the composed decision."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, getter
from research.m9.compose import HERE, TARGETS


def run(replay, source, scratch):
    getter(replay, source, scratch, TARGETS, HERE / "composition.lean",
           target="meta-freelist", change=("meta.go", "return m.freelist\n", "return m.pgid\n"),
           test="TestVergoMetaBaseline", witness="SetFreelist at 0x0",
           contract=("h.f_freelist", "h.f_pgid"))


if __name__ == "__main__":
    main(run)
