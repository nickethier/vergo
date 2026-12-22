"""Replay the bbolt page classification milestone on temporary source copies."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


PIN = "dd14c152b0da15b6d1568e146295dfdd57906cff"
HERE = Path(__file__).resolve().parent
PACKAGE = "go.etcd.io/bbolt/internal/common"
COMMON = Path("internal/common")
BRANCH = "Page.IsBranchPage"
VALID = "Page.IsValidPage"
REQUIRED = {
    "NewInBucket", "InBucket.RootPage", "InBucket.InSequence", BRANCH,
    "Page.IsLeafPage", "Page.IsMetaPage", "Page.IsFreelistPage", VALID,
}
STRETCH = {"Page.Id", "Page.Flags", "Page.Count", "Page.Overflow"}
ARCHES = ("amd64", "386")
PLATFORMS = {f"linux/{arch}" for arch in ARCHES}
BASE_FLAGS = [0x01, 0x02, 0x04, 0x10]
UPDATES = {
    "InBucket.SetRootPage", "InBucket.SetInSequence", "InBucket.IncSequence",
    "Page.SetId", "Page.SetFlags", "Page.SetCount", "Page.SetOverflow",
}
BASE_VALID = """\treturn p.IsBranchPage() ||
\t\tp.IsLeafPage() ||
\t\tp.IsMetaPage() ||
\t\tp.IsFreelistPage()"""
REORDERED = """\treturn p.IsMetaPage() ||
\t\tp.IsLeafPage() ||
\t\tp.IsBranchPage() ||
\t\tp.IsFreelistPage()"""
NEGATIVE_METHODS = {
    "Page.vergoChallengeHiddenStore", "Page.vergoChallengeFieldAddress",
    "Page.vergoChallengeNil", "Page.vergoChallengeUnsafe",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def file_digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proof_inputs(module):
    files = [module / "vergo.yaml", *sorted((module / "verify").rglob("*.lean"))]
    return {path.relative_to(module): file_digest(path) for path in files}


def replace_once(path, old, new):
    source = path.read_text()
    require(source.count(old) == 1, f"expected exactly one edit site in {path}")
    path.write_text(source.replace(old, new, 1))


def install_fixture(module, name):
    with (module / COMMON / name).open("x") as file:
        file.write((HERE / (name + ".in")).read_text())


def pinned_source_head(source):
    git = ["git", "-C", source]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    ancestor = subprocess.run([*git, "merge-base", "--is-ancestor", PIN, head], capture_output=True)
    require(ancestor.returncode == 0, f"bbolt {head} does not descend from {PIN}")
    go_files = ["*.go", "go.mod", "go.sum"]
    changes = subprocess.check_output(
        [*git, "diff", "--name-status", "--no-renames", "-z", PIN, "--", *go_files], text=True)
    fields = changes.rstrip("\0").split("\0")
    unexpected = [path for status, path in zip(fields[::2], fields[1::2])
                  if status != "A" or not path.endswith("_test.go")]
    untracked = subprocess.check_output([*git, "ls-files", "--others", "-z", "--", *go_files], text=True)
    unexpected.extend(path for path in untracked.split("\0") if path and not path.endswith("_test.go"))
    require(not unexpected, f"Go inputs differ from the source pin: {', '.join(unexpected)}")
    return head


class Replay:
    def __init__(self, binary, evidence):
        self.binary = binary
        self.evidence = evidence
        self.env = dict(os.environ, GOOS="linux", GOARCH="amd64", CGO_ENABLED="0",
                        GOWORK="off", GOFLAGS="", GOTOOLCHAIN="local")

    def run(self, module, label, args, *, arch="amd64", success=True):
        result = subprocess.run(args, cwd=module, env=dict(self.env, GOARCH=arch),
                                text=True, capture_output=True, timeout=600)
        if self.evidence is not None:
            (self.evidence / f"{label}.stdout").write_text(result.stdout)
            (self.evidence / f"{label}.stderr").write_text(result.stderr)
        require((result.returncode == 0) == success,
                f"{label}: unexpected exit status {result.returncode}\n"
                f"{result.stderr}\n{result.stdout[:2000]}")
        return result.stdout

    def json(self, module, label, *args, arch="amd64", success=True):
        return json.loads(self.run(module, label, [self.binary, *args], arch=arch, success=success))

    def module_checks(self, module, label, command, *targets, success=True):
        result = self.json(module, label, command, "--json", "--full", *targets, success=success)
        require(result["status"] == ("ok" if success else "error"), f"{label}: bad status")
        report = result["result"]
        require(report["manifest_sha256"] == file_digest(module / "vergo.yaml"),
                f"{label}: unexpected manifest digest")
        checks = {(c["function"], c["platform"]): c for c in report["checks"]}
        require(len(checks) == len(report["checks"]) == report["required"],
                f"{label}: duplicate or missing checks")
        return checks

    def challenge_targets(self, module):
        inventory = self.json(module, "manifest-inventory", "status", "--json", success=False)
        targets = {}
        for check in inventory["result"]["checks"]:
            selector = check.get("function")
            if check["package_selector"] == PACKAGE and selector in REQUIRED | STRETCH:
                target = targets.setdefault(selector, check["target"])
                require(target == check["target"], f"manifest has multiple targets for {selector}")
        require(REQUIRED <= targets.keys(), f"manifest is missing targets {REQUIRED - targets.keys()}")
        return sorted(targets.values())

    def scan(self, module, label, arch, pattern):
        result = self.json(module, f"{label}-{arch}", "scan", "--json", pattern, arch=arch)
        data = result["result"]
        require(result["status"] == "ok" and data["stats"]["load_errors"] == 0,
                f"{label}/{arch}: Go package loading failed")
        package = next(p for p in data["packages"] if p["package"] == PACKAGE)
        require(package["int_bits"] == (64 if arch == "amd64" else 32),
                f"{label}/{arch}: unexpected word size")
        candidates = {s["selector"] for s in package["symbols"] if s["status"] == "candidate"}
        require(REQUIRED <= candidates, f"{label}/{arch}: missing candidates {REQUIRED - candidates}")
        blockers = {s["selector"]: s["blocker"] for s in package["symbols"] if s["status"] == "blocked"}
        require("Page.Meta" in blockers, f"{label}/{arch}: admitted unsafe page reinterpretation")
        # M7 blocks all seven updates. M8 admits them under a distinct domain.
        writable = {s["selector"] for s in package["symbols"] if s.get("writable_receiver")}
        require(UPDATES <= blockers.keys() or UPDATES <= (candidates & writable),
                f"{label}/{arch}: inconsistent header update eligibility")
        return data, blockers

    def native(self, module, label, branch_flags, valid_flags):
        expected = {
            "Branch": branch_flags, "Valid": valid_flags,
            "Witnesses": {str(f): [f in branch_flags, f in valid_flags] for f in (1, 3, 16)},
        }
        for arch in ARCHES:
            output = self.run(module, f"{label}-native-{arch}",
                              ["go", "test", "-v", "-count=1", "-run",
                               "^TestVergoMilestone7NativeReplay$", "./internal/common"], arch=arch)
            probes = [line.removeprefix("m7-native ") for line in output.splitlines()
                      if line.startswith("m7-native ")]
            require(len(probes) == 1 and json.loads(probes[0]) == expected,
                    f"{label}/{arch}: unexpected native result\n{output}")
            witnesses = {hex(int(f)): valid for f, (_, valid) in expected["Witnesses"].items()}
            print(f"{label} linux/{arch} Go accepted {[hex(f) for f in valid_flags]}, "
                  f"validity witnesses {witnesses}", flush=True)

    def positive(self, module, label, targets):
        checks = self.module_checks(module, f"{label}-verify", "verify", *targets)
        selectors = {name for name, _ in checks}
        require(REQUIRED <= selectors, f"{label}: missing required targets {REQUIRED - selectors}")
        require(checks.keys() == {(name, arch) for name in selectors for arch in PLATFORMS},
                f"{label}: incomplete two-platform manifest")
        require(all(c["package"] == PACKAGE and c["status"] == "model_proved"
                    and c["property"] == "model_proved" and c["freshness"] == "fresh"
                    and c["translation"] == "translation_validated" for c in checks.values()),
                f"{label}: incomplete proofs")
        print(f"{label} proved {len(checks)} of {len(checks)} checks", flush=True)
        return checks

    def stale(self, module, label, baseline, affected):
        targets = [baseline[name, "linux/amd64"]["target"] for name in sorted(affected)]
        checks = self.module_checks(module, f"{label}-status", "status", *targets, success=False)
        require(checks.keys() == {(name, arch) for name in affected for arch in PLATFORMS},
                f"{label}: missing stale checks")
        require(all(c["freshness"] == "stale" and c["status"] == "stale_receipt"
                    and c["property"] != "model_proved" for c in checks.values()),
                f"{label}: changed source kept current evidence")
        print(f"{label} recorded stale evidence for {', '.join(sorted(affected))} on both platforms",
              flush=True)
        return targets

    def regression(self, module, label, baseline, affected, *, package=PACKAGE):
        targets = self.stale(module, label, baseline, affected)
        translations = {}
        for arch in ARCHES:
            for name in sorted(affected):
                key = (name, f"linux/{arch}")
                translated = self.json(module, f"{label}-validate-{name}-{arch}", "validate",
                                       "-pkg", package, "-func", name, "-profile", "auto", arch=arch)
                require(translated["status"] == "translation_validated"
                        and translated["translation"] == "ir_model_agreement",
                        f"{label}/{key}: mutation did not validate against the IR")
                require(translated["ir_sha256"] != baseline[key]["report"]["ir_sha256"],
                        f"{label}/{key}: mutation did not reach the IR")
                translations[key] = translated["ir_sha256"]
        checks = self.module_checks(module, f"{label}-verify", "verify", *targets, success=False)
        require(checks.keys() == translations.keys(), f"{label}: did not verify every translated mutation")
        for key, check in checks.items():
            engine = check["report"]
            require(check["status"] == "proof_error" and check["freshness"] == "fresh"
                    and check["eligibility"] == "eligible" and engine["ir_sha256"] == translations[key],
                    f"{label}/{key}: expected an eligible proof failure on the changed IR")
            diagnostics = engine["lean_diagnostics"]
            require(diagnostics, f"{label}/{key}: proof failure had no diagnostic")
            for diagnostic in diagnostics:
                print(f"{label} {key[0]} {key[1]} proof error "
                      f"{diagnostic['file']}:{diagnostic['line']}:{diagnostic['column']} "
                      f"{diagnostic['message'].splitlines()[0]}", flush=True)


def run_challenges(source, scratch, replay):
    clean = scratch / "baseline"
    shutil.copytree(source, clean, ignore=shutil.ignore_patterns(".git", ".vergo"))
    frozen = proof_inputs(clean)
    print(f"Copied the benchmark with manifest SHA-256 {frozen[Path('vergo.yaml')]}", flush=True)
    targets = replay.challenge_targets(clean)
    install_fixture(clean, "vergo_m7_native_replay_test.go")
    doctor = replay.json(clean, "baseline-doctor", "doctor", "--json")["result"]
    require(doctor["GOVERSION"] == "go1.26.12", f"unexpected Go toolchain {doctor['GOVERSION']}")
    for arch in ARCHES:
        data, _ = replay.scan(clean, "baseline-scan", arch, "./...")
        candidates = sorted(s["qualified_name"] for p in data["packages"] for s in p.get("symbols", [])
                            if s["status"] == "candidate")
        print(f"baseline linux/{arch} {data['stats']['packages']} packages, "
              f"{len(candidates)} candidates", flush=True)
        for candidate in candidates:
            print(f"  {candidate}", flush=True)
        replay.run(clean, f"baseline-go-test-{arch}",
                   ["go", "test", "-count=1", "./internal/common"], arch=arch)
    replay.native(clean, "baseline", [1], BASE_FLAGS)
    baseline = replay.positive(clean, "baseline", targets)
    current = replay.module_checks(clean, "baseline-status", "status", *targets)
    require(current.keys() == baseline.keys() and all(c["freshness"] == "fresh" for c in current.values()),
            "baseline: verification did not leave fresh receipts")

    def edit_copy(label, before, after, *, check_copy=False):
        copy = scratch / label
        shutil.copytree(clean, copy)
        if check_copy:
            target = baseline[VALID, "linux/amd64"]["target"]
            checks = replay.module_checks(copy, f"{label}-before-edit-status", "status", target)
            require(checks.keys() == {(VALID, arch) for arch in PLATFORMS}
                    and all(c["freshness"] == "fresh" for c in checks.values()),
                    f"{label}: unchanged copy did not retain caller evidence")
        replace_once(copy / COMMON / "page.go", before, after)
        return copy

    reordered = edit_copy("reordered", BASE_VALID, REORDERED)
    replay.stale(reordered, "reordered", baseline, {VALID})
    replay.native(reordered, "reordered", [1], BASE_FLAGS)
    replay.positive(reordered, "reordered", targets)

    equality = edit_copy("branch-equals-three", "return p.flags == BranchPageFlag", "return p.flags == 0x03",
                         check_copy=True)
    require(BASE_VALID in (equality / COMMON / "page.go").read_text(), "equality edit modified the caller")
    replay.native(equality, "branch-equals-three", [3], [2, 3, 4, 16])
    replay.regression(equality, "branch-equals-three", baseline, {BRANCH, VALID})

    omitted = edit_copy("omit-freelist", BASE_VALID, BASE_VALID.removesuffix(" ||\n\t\tp.IsFreelistPage()"))
    replay.native(omitted, "omit-freelist", [1], [1, 2, 4])
    replay.regression(omitted, "omit-freelist", baseline, {VALID})

    negative = scratch / "negative"
    shutil.copytree(clean, negative)
    install_fixture(negative, "vergo_m7_readonly_rejections.go")
    for arch in ARCHES:
        _, blockers = replay.scan(negative, "negative-scan", arch, "./internal/common")
        for name in sorted(NEGATIVE_METHODS):
            require(name in blockers, f"negative/linux/{arch}: admitted {name}")
            blocker = blockers[name]
            location = blocker.get("location", {})
            require(location.get("line", 0) > 0, f"negative/linux/{arch}: no source location for {name}")
            blocked = replay.json(negative, f"negative-validate-{name}-{arch}", "validate",
                                  "-pkg", PACKAGE, "-func", name, "-profile", "auto", arch=arch, success=False)
            require(blocked["status"] == "unsupported" and "model_sha256" not in blocked,
                    f"negative/linux/{arch}: validation reached translation for {name}")
            print(f"negative linux/{arch} {name} {blocker['code']} "
                  f"{location['file']}:{location['line']}:{location.get('column', 0)} "
                  f"{blocker['message']}", flush=True)

    for module in (clean, reordered, equality, omitted, negative):
        require(proof_inputs(module) == frozen, f"{module.name}: manifest, contract, or proof changed")
    print("Verified identical manifest, contract and proof bytes across all runs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to an installed Vergo binary")
    parser.add_argument("--bbolt", type=Path, default=HERE.parents[2] / "bbolt", help="pinned bbolt checkout")
    parser.add_argument("--evidence-dir", type=Path, help="new directory for command output")
    args = parser.parse_args()
    start = time.monotonic()
    try:
        source = args.bbolt.resolve(strict=True)
        binary = args.binary.resolve(strict=True)
        head = pinned_source_head(source)
        if args.evidence_dir is not None:
            args.evidence_dir.mkdir()
        print(f"bbolt benchmark {head}, bbolt source {PIN}, Vergo binary SHA-256 {file_digest(binary)}", flush=True)
        with tempfile.TemporaryDirectory(prefix="m7-bbolt-") as scratch:
            run_challenges(source, Path(scratch), Replay(binary, args.evidence_dir))
    except (OSError, RuntimeError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(f"bbolt challenge completed in {time.monotonic() - start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
