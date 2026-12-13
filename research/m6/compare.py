"""Re-emit the pre-M6 standard-library models on both target architectures."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PROFILES = {
    "scan": {
        "Equal": "equal", "Index": "index", "Contains": "contains",
        "Min": "min", "Max": "max",
    },
    "ordered": {
        "IsSorted": "sorted", "Compare": "lex", "BinarySearch": "binary",
    },
    "mutable": {
        "Reverse": "reverse", "reverseRangeOrdered": "reverse-range",
        "insertionSortOrdered": "insertion", "partitionEqualOrdered": "partition-equal",
        "partitionOrdered": "partition", "partialInsertionSortOrdered": "partial-insertion",
        "siftDownOrdered": "sift-down", "heapSortOrdered": "heap-sort",
        "breakPatternsOrdered": "break-patterns", "pdqsortOrdered": "pdqsort",
        "Sort": "sort",
    },
}


def arguments(package, name):
    args = ["emit", "-pkg", package, "-machine" if "," in name else "-func", name]
    if package == "slices":
        for profile, specs in PROFILES.items():
            if name in specs:
                return args + ["-profile", profile, "-spec", specs[name]]
    if package in ("cmp", "math/bits"):
        return args + ["-profile", "ordered", "-spec", name.lower()]
    return args + ["-profile", "auto"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to the installed Vergo binary")
    binary = parser.parse_args().binary.resolve(strict=True)
    targets = {"386": set(), "amd64": set()}
    mismatches = 0
    rows = (HERE / "models.sha256").read_text().splitlines()
    for row in rows:
        arch, package, name, expected = row.split()
        targets[arch].update((package, f) for f in name.split(","))
        model = subprocess.check_output(
            [binary, *arguments(package, name)], cwd=ROOT,
            env=dict(os.environ, GOOS="linux", GOARCH=arch),
        )
        actual = hashlib.sha256(model).hexdigest()
        if actual != expected:
            mismatches += 1
            print(arch, package, name, "expected", expected, "got", actual)
    if len(rows) != 64 or len(targets["386"]) != 42 or targets["386"] != targets["amd64"]:
        sys.exit("Incomplete model inventory")
    if mismatches:
        sys.exit(f"{mismatches} emitted models changed")
    print("64 model digests match across 42 entry points on linux/386 and linux/amd64")


if __name__ == "__main__":
    main()
