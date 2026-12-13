"""Compile the three read-after-write theorems from fresh Vergo evidence."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = {
    "bucket-set-sequence": ("SetSequence", "InBucket.SetInSequence"),
    "bucket-inc": ("Advance", "InBucket.IncSequence"),
    "bucket-sequence": ("Sequence", "InBucket.InSequence"),
    "bucket-root": ("Root", "InBucket.RootPage"),
    "page-set-flags": ("SetFlags", "Page.SetFlags"),
    "page-set-count": ("SetCount", "Page.SetCount"),
    "page-valid": ("Valid", "Page.IsValidPage"),
    "leaf-set-flags": ("SetLeaf", "leafPageElement.SetFlags"),
    "leaf-bucket": ("IsBucket", "leafPageElement.IsBucketEntry"),
}
THEOREMS = ("bucketRoundTrip", "pageRoundTrip", "leafRoundTrip")
PACKAGE = "go.etcd.io/bbolt/internal/common"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def assemble(binary, module, arch, checks, environ=None):
    env = dict(environ or os.environ, GOOS="linux", GOARCH=arch)
    prelude = None
    schemas = {}
    methods = []
    for target, (namespace, selector) in TARGETS.items():
        check = checks[target, "linux/" + arch]
        require(check["package"] == PACKAGE and check["function"] == selector
                and check["freshness"] == "fresh" and check["property"] == "model_proved"
                and check["translation"] == "translation_validated", f"invalid check for {target}")
        report = check["report"]
        args = [binary, "obligations", "-pkg", PACKAGE, "-func", selector,
                "-profile", "auto", "-contract", check["contract"]]
        current = json.loads(subprocess.check_output(args, cwd=module, env=env))
        model = current["modules"]["Model"]
        require(current["ir_sha256"] == report["ir_sha256"]
                and digest(model) == report["module_sha256"]["Model"]
                and current["render_interfaces_sha256"] == report["render_interfaces_sha256"],
                f"{target}: extracted model differs from receipt")
        # Share only byte-identical record definitions and the SSA interpreter.
        base, found, rest = model.partition("structure GoRecords.")
        require(found and (prelude is None or prelude == base), "incompatible interpreter")
        prelude = base
        declaration, found, body = rest.partition("  deriving DecidableEq, Repr\n")
        require(found, f"{target}: missing record declaration")
        schema = "structure GoRecords." + declaration + found
        receiver = selector.split(".")[0]
        require(schemas.setdefault(receiver, schema) == schema, "incompatible receiver layouts")
        parts = [f"namespace {namespace}", body]
        for kind, dep in [("contract", "Model"), ("proof", "Contract")]:
            source = (module / check[kind]).read_bytes().decode()
            header = "import " + dep + "\n"
            require(digest(source) == report[kind + "_sha256"] and source.startswith(header),
                    f"{target}: {kind} differs from receipt or has unexpected imports")
            parts.append(source[len(header):])
        methods.append("\n".join(parts + [f"end {namespace}"]))
    return "\n".join([prelude, *schemas.values(), *methods,
                      (HERE / "composition.lean").read_text()])


def audit(source, directory):
    # Only the separate audit process supplies the axiom report.
    env = dict(os.environ, LEAN_PATH=str(directory))
    (directory / "Models.lean").write_text(source)
    subprocess.run(["lean", "-o", "Models.olean", "Models.lean"], cwd=directory, env=env, check=True)
    audit_source = "import Models\n" + "".join(f"#print axioms {t}\n" for t in THEOREMS)
    (directory / "Audit.lean").write_text(audit_source)
    lines = subprocess.check_output(["lean", "Audit.lean"], cwd=directory, env=env, text=True).splitlines()
    require(len(lines) == len(THEOREMS), "incomplete Lean audit")
    for name, line in zip(THEOREMS, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        require(line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
                f"unexpected axiom report: {line}")


def replay(binary, module):
    raw = subprocess.check_output([binary, "status", "--json", *TARGETS], cwd=module)
    rows = json.loads(raw)["result"]["checks"]
    checks = {(c["target"], c["platform"]): c for c in rows}
    require(len(checks) == len(rows) == 2 * len(TARGETS), "incomplete evidence matrix")
    for arch in ("amd64", "386"):
        source = assemble(binary, module, arch, checks)
        with tempfile.TemporaryDirectory() as temp:
            audit(source, Path(temp))
        print(f"linux/{arch}: {len(THEOREMS)} corollaries passed, source SHA-256 {digest(source)}",
              flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: compose.py VERGO_BINARY BBOLT_CHECKOUT")
    replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
