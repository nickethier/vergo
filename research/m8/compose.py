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


def collect_schemas(model, schemas):
    # Vergo emits dependencies first. Keep that order, even when a type is
    # shared by a constructor and a method on its enclosing record.
    marker = "structure GoRecords."
    base, found, rest = model.partition(marker)
    if not found:
        prelude, end, body = model.partition("end Vergo\n")
        require(end, "missing interpreter")
        return prelude + end, body
    while True:
        declaration, end, body = rest.partition("  deriving DecidableEq, Repr\n")
        name, where, _ = declaration.partition(" where\n")
        require(end and where and name and "\n" not in name, "invalid record declaration")
        schema = marker + declaration + end
        require(schemas.setdefault(name, schema) == schema, f"incompatible layouts for {name}")
        if not body.lstrip().startswith(marker):
            return base, body
        rest = body.lstrip()[len(marker):]


def assemble(binary, module, arch, checks, environ=None, *, targets=TARGETS,
             composition=HERE / "composition.lean"):
    env = dict(environ or os.environ, GOOS="linux", GOARCH=arch)
    prelude = None
    schemas = {}
    methods = []
    for target, (namespace, selector) in targets.items():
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
        base, body = collect_schemas(model, schemas)
        require(prelude is None or prelude == base, "incompatible interpreter")
        prelude = base
        parts = [f"namespace {namespace}", body]
        for kind, dep in [("contract", "Model"), ("proof", "Contract")]:
            source = (module / check[kind]).read_bytes().decode()
            header = "import " + dep + "\n"
            require(digest(source) == report[kind + "_sha256"] and source.startswith(header),
                    f"{target}: {kind} differs from receipt or has unexpected imports")
            parts.append(source[len(header):])
        methods.append("\n".join(parts + [f"end {namespace}"]))
    return "\n".join([prelude, *schemas.values(), *methods,
                      composition.read_text()])


def audit(source, directory, theorems=THEOREMS):
    # Only the separate audit process supplies the axiom report.
    env = dict(os.environ, LEAN_PATH=str(directory))
    (directory / "Models.lean").write_text(source)
    subprocess.run(["lean", "-o", "Models.olean", "Models.lean"], cwd=directory, env=env, check=True)
    audit_source = "import Models\n" + "".join(f"#print axioms {t}\n" for t in theorems)
    (directory / "Audit.lean").write_text(audit_source)
    lines = subprocess.check_output(["lean", "Audit.lean"], cwd=directory, env=env, text=True).splitlines()
    require(len(lines) == len(theorems), "incomplete Lean audit")
    for name, line in zip(theorems, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        require(line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
                f"unexpected axiom report: {line}")


def replay(binary, module, targets=TARGETS, theorems=THEOREMS, composition=HERE / "composition.lean"):
    raw = subprocess.check_output([binary, "status", "--json", "--full", *targets], cwd=module)
    rows = json.loads(raw)["result"]["checks"]
    checks = {(c["target"], c["platform"]): c for c in rows}
    require(len(checks) == len(rows) == 2 * len(targets), "incomplete evidence matrix")
    for arch in ("amd64", "386"):
        source = assemble(binary, module, arch, checks, targets=targets, composition=composition)
        with tempfile.TemporaryDirectory() as temp:
            audit(source, Path(temp), theorems)
        print(f"linux/{arch}: {len(theorems)} corollaries passed, source SHA-256 {digest(source)}",
              flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: compose.py VERGO_BINARY BBOLT_CHECKOUT")
    replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
