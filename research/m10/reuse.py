"""Check independent freelist methods against the unchanged Pgids proofs."""
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import main, prove
from research.m7.challenge import require


def run(replay, source, scratch):
    module = scratch / "bbolt"
    shutil.copytree(source, module, ignore=shutil.ignore_patterns(".git", ".vergo"))
    targets = {}
    with (module / "vergo.yaml").open("a") as manifest:
        for method in ("Len", "Less", "Swap"):
            target = "txids-" + method.lower()
            targets[target] = "txIDx." + method
            shared = "verify/pgids-" + method.lower()
            manifest.write(f"""    - name: {target}
      engine: lean
      package: go.etcd.io/bbolt/internal/freelist
      func: {targets[target]}
      profile: auto
      contract: {shared}/Contract.lean
      proof: {shared}/Proof.lean
""")
    checks = prove(replay, module, "freelist", targets)
    require(all(c["package"] == "go.etcd.io/bbolt/internal/freelist" for c in checks.values()),
            "wrong package for reuse checks")
    print(f"{len(checks)} freelist checks passed with unmodified Pgids contracts and proofs")


if __name__ == "__main__":
    main(run)
