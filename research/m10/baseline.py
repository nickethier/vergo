"""Run native Pgids controls on an isolated, pinned bbolt tree."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.bbolt_challenges import native
from research.m7.challenge import COMMON, Replay, replace_once

PIN = "c33682e3617ffeebc908dbb135c05e7168a14f34"
SWAP = "func (s Pgids) Swap(i, j int)      { "
ORIGINAL = SWAP + "s[i], s[j] = s[j], s[i]"
CASES = [
    ("capacity", "Pgids.Len", "func (s Pgids) Len() int           { return len(s) }",
     "func (s Pgids) Len() int           { return cap(s) }", "Len mismatch"),
    ("signed", "Pgids.Less", "s[i] < s[j]", "int64(s[i]) < int64(s[j])", "Less mismatch"),
    ("equal", "Pgids.Less", "s[i] < s[j]", "s[i] <= s[j]", "Less mismatch"),
    ("sequential", "Pgids.Swap", ORIGINAL, SWAP + "s[i] = s[j]; s[j] = s[i]", "Swap mismatch"),
    ("early-write", "Pgids.Swap", ORIGINAL, SWAP + "v := s[i]; s[i] = 0; s[i] = s[j]; s[j] = v", "Swap mismatch"),
    ("temporary", "Pgids.Swap", ORIGINAL, SWAP + "v := s[i]; s[i] = s[j]; s[j] = v", None),
]


def run(source, module):
    archive = module / "src.tar"
    subprocess.run(["git", "-C", source, "archive", "-o", archive, PIN], check=True)
    subprocess.run(["tar", "-xf", archive, "-C", module], check=True)
    shutil.copyfile(HERE / "pgids_test.go.txt", module / COMMON / "vergo_pgids_test.go")
    replay = Replay(None, None)
    page = module / COMMON / "page.go"
    original = page.read_text()
    native(replay, module, "original", "TestVergoPgidsBaseline", None)
    for label, _, old, new, witness in CASES:
        page.write_text(original)
        replace_once(page, old, new)
        native(replay, module, label, "TestVergoPgidsBaseline", witness)
        print(f"Passed {label} on both widths")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: baseline.py BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as tmp:
        run(sys.argv[1], Path(tmp))
