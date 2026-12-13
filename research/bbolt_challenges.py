"""Shared mutation checks for bbolt methods and their composed proofs."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from research.m7.challenge import ARCHES, COMMON, PLATFORMS, Replay, proof_inputs, replace_once, require
from research.m8.compose import assemble


def main(run):
    if len(sys.argv) != 3:
        sys.exit(f"usage: {Path(sys.argv[0]).name} VERGO_BINARY BBOLT_CHECKOUT")
    with tempfile.TemporaryDirectory() as temp:
        run(Replay(Path(sys.argv[1]).resolve(), None), Path(sys.argv[2]).resolve(), Path(temp))


def native(replay, module, label, test, witness):
    for arch in ARCHES:
        output = replay.run(module, f"{label}-{arch}",
                            ["go", "test", "-count=1", "-run", f"^{test}$", "./internal/common"],
                            arch=arch, success=witness is None)
        require("no tests to run" not in output, f"{label}: missing {test}")
        if witness is not None:
            require(witness in output, f"{label}: missing native witness {witness}")


def prove(replay, module, label, targets):
    checks = replay.module_checks(module, label, "verify", *targets)
    expected = {(method, platform): key for key, method in targets.items() for platform in PLATFORMS}
    require(checks.keys() == expected.keys(), f"{label}: incomplete proof matrix")
    for key, check in checks.items():
        require(check["target"] == expected[key] and check["freshness"] == "fresh"
                and check["property"] == "model_proved" and check["translation"] == "translation_validated",
                f"{label}: invalid proof for {key}")
    return checks


def mutations(replay, source, scratch, targets, cases):
    base = scratch / "baseline"
    shutil.copytree(source, base, ignore=shutil.ignore_patterns(".git", ".vergo"))
    frozen = proof_inputs(base)
    baseline = prove(replay, base, "baseline", targets)
    for label, file, old, new, target, test, witness in cases:
        module = scratch / label
        shutil.copytree(base, module)
        replace_once(module / COMMON / file, old, new)
        require((target is None) == (witness is None), f"{label}: inconsistent mutation")
        native(replay, module, label, test, witness)
        if target:
            replay.regression(module, label, baseline, {targets[target]})
        else:
            prove(replay, module, label, targets)
        require(proof_inputs(module) == frozen, f"{label}: proof inputs changed")
        print(f"Passed {label}", flush=True)


def getter(replay, source, scratch, targets, composition, *, target, change, test, witness, contract):
    module = scratch / "bbolt"
    shutil.copytree(source, module, ignore=shutil.ignore_patterns(".git", ".vergo"))
    selectors = {key: selector for key, (_, selector) in targets.items()}
    baseline = prove(replay, module, "baseline", selectors)
    file, old, new = change
    replace_once(module / COMMON / file, old, new)
    native(replay, module, "getter", test, witness)
    replay.regression(module, "getter", baseline, {selectors[target]})

    # Accept the wrong getter in its contract alone. Individual proofs must
    # now succeed while the unchanged round-trip theorem still fails.
    replace_once(module / "verify" / target / "Contract.lean", *contract)
    revised = prove(replay, module, "revised", selectors)
    checks = {(c["target"], c["platform"]): c for c in revised.values()}
    for arch in ARCHES:
        text = assemble(replay.binary, module, arch, checks, replay.env, targets=targets,
                        composition=composition)
        path = scratch / "Mutant.lean"
        path.write_text(text)
        result = subprocess.run(["lean", path.name], cwd=scratch, text=True, capture_output=True)
        require(result.returncode != 0 and f"{targets[target][0]}.proved" in result.stdout
                and "type mismatch" in result.stdout.lower(),
                f"{arch}: expected a mismatch for {target}, got {result.stdout[:1200]}")
        print(f"{arch}: individual proofs passed, composition rejected {target}")
