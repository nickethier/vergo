"""Check that a changed metadata getter invalidates the composed decision."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from compose import HERE, TARGETS
from research.m8.compose import assemble, require

sys.path.insert(0, str(HERE.parent / "m7"))
from challenge import ARCHES, COMMON, Replay, replace_once


def challenge(binary, source, scratch):
    replay = Replay(binary, None)
    module = scratch / "bbolt"
    shutil.copytree(source, module, ignore=shutil.ignore_patterns(".git", ".vergo"))
    baseline = replay.module_checks(module, "baseline", "verify", *TARGETS)
    replace_once(module / COMMON / "meta.go", "return m.freelist\n", "return m.pgid\n")
    for arch in ARCHES:
        result = replay.run(module, f"getter-{arch}",
                            ["go", "test", "-count=1", "-run", "^TestVergoMetaBaseline$",
                             "./internal/common"], arch=arch, success=False)
        require("SetFreelist at 0x0" in result, "expected freelist zero to expose wrong getter")
    replay.regression(module, "getter", baseline, {"Meta.Freelist"})

    # Accept the wrong field in the getter contract alone. The individual
    # proofs now agree with the code, but the observation after SetFreelist
    # must still disagree with the unchanged round-trip theorem.
    replace_once(module / "verify/meta-freelist/Contract.lean", "h.f_freelist", "h.f_pgid")
    revised = replay.module_checks(module, "revised", "verify", *TARGETS)
    checks = {(c["target"], c["platform"]): c for c in revised.values()}
    for arch in ARCHES:
        text = assemble(binary, module, arch, checks, replay.env, targets=TARGETS,
                        composition=HERE / "composition.lean")
        path = scratch / "Mutant.lean"
        path.write_text(text)
        result = subprocess.run(["lean", path.name], cwd=scratch, text=True, capture_output=True)
        require(result.returncode != 0 and "Free.proved" in result.stdout
                and "type mismatch" in result.stdout.lower(),
                f"{arch}: expected a freelist mismatch, got {result.stdout[:1200]}")
        print(f"{arch}: revised getter passed individually and failed the freelist theorem")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: getter_challenge.py VERGO_BINARY BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as temp:
        challenge(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(temp))
