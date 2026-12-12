"""Compare K1 proofs on a shared, precompiled Lean base, alternating order."""
from pathlib import Path
from statistics import median
from subprocess import run
from sys import argv
from time import perf_counter_ns

work = Path(argv[1])
src = Path("Semantics.lean").read_text()
base, proofs = src.split("theorem fits_direct", 1)
direct, sim = proofs.split("theorem fits_sim", 1)
sim = sim.split("theorem quot_direct", 1)[0]
(work / "Base.lean").write_text(base + "end Vergo\n")
run(["lean", "-R", work, "-o", work / "Base.olean", work / "Base.lean"], check=True)
cases = {"Direct": "theorem fits_direct" + direct, "Composed": "theorem fits_sim" + sim}
for name, proof in cases.items():
    (work / (name + ".lean")).write_text("import Base\nnamespace Vergo\n" + proof + "end Vergo\n")
times = {name: [] for name in cases}
for trial in range(6):
    for name in (cases if trial % 2 == 0 else reversed(cases)):
        start = perf_counter_ns()
        run(["lean", "-R", work, work / (name + ".lean")], check=True)
        times[name].append(round((perf_counter_ns() - start) / 1e6))
for name, values in times.items():
    lines = len([s for s in cases[name].splitlines() if s.strip()])
    print(name, "nonblank lines", lines, "wall_ms", values, "median", median(values))
