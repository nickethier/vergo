"""Reject incompatible definitions of the same nested bucket in one replay."""

import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.m8.compose import PACKAGE, collect_schemas, require


def run(binary, module, arch):
    def emit(selector):
        return subprocess.check_output(
            [binary, "emit", "-pkg", PACKAGE, "-func", selector, "-profile", "auto"],
            cwd=module, env=dict(os.environ, GOOS="linux", GOARCH=arch), text=True)

    nested = emit("Meta.SetRootBucket")
    standalone = emit("NewInBucket")
    schemas = {}
    collect_schemas(nested, schemas)
    require(list(schemas) == ["«InBucket»", "«Meta»"], "unexpected schema order")
    collect_schemas(standalone, schemas)
    require(len(schemas) == 2, "expected a shared bucket declaration")
    root = "  «f_root» : BitVec 64"
    seq = "  «f_sequence» : BitVec 64"
    fields = root + "\n" + seq
    require(standalone.count(fields) == 1, "missing bucket fields")
    changed = standalone.replace(fields, seq + "\n" + root)
    try:
        collect_schemas(changed, schemas)
    except RuntimeError as error:
        require("incompatible layouts for «InBucket»" in str(error), str(error))
    else:
        raise RuntimeError("accepted conflicting nested bucket layouts")
    print(f"linux/{arch}: shared identical bucket and rejected reversed fields")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: schema_challenge.py VERGO_BINARY BBOLT_CHECKOUT")
    for platform in ("amd64", "386"):
        run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), platform)
