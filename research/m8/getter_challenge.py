"""Show that even a re-proved getter can break an unchanged composition."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from compose import TARGETS, assemble, require

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m7"))
from challenge import ARCHES, COMMON, Replay, replace_once


def challenge(binary, source, scratch):
    replay = Replay(binary, None)
    module = scratch / "bbolt"
    shutil.copytree(source, module, ignore=shutil.ignore_patterns(".git", ".vergo"))
    baseline = replay.module_checks(module, "baseline", "verify", *TARGETS)
    replace_once(module / COMMON / "bucket.go", "return b.root\n", "return b.root + 1\n")
    for arch in ARCHES:
        result = replay.run(module, f"getter-{arch}",
                            ["go", "test", "-count=1", "-run", "^TestVergoBucketHeader$", "./internal/common"],
                            arch=arch, success=False)
        require("--- FAIL: TestVergoBucketHeader" in result, "missing native getter failure")
    replay.regression(module, "getter", baseline, {"InBucket.RootPage"})

    # Deliberately accept the changed getter in a disposable spec. All nine
    # individual proofs now pass. The original composition must still fail.
    replace_once(module / "verify/bucket-root/Contract.lean", "      root\n", "      root + 1\n")
    revised = replay.module_checks(module, "revised", "verify", *TARGETS)
    checks = {(c["target"], c["platform"]): c for c in revised.values()}
    for arch in ARCHES:
        source_text = assemble(binary, module, arch, checks, replay.env)
        path = scratch / "Mutant.lean"
        path.write_text(source_text)
        result = subprocess.run(["lean", path.name], cwd=scratch, text=True, capture_output=True)
        require(result.returncode != 0 and "Root.proved" in result.stdout
                and "type mismatch" in result.stdout.lower(),
                f"{arch}: expected a mismatch in the bucket theorem, got {result.stdout[:1200]}")
        print(f"{arch}: revised individual proofs passed, bucket round trip rejected the new getter")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: getter_challenge.py VERGO_BINARY BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as temp:
        challenge(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
