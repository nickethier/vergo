"""Display the fresh and reused timing boundaries separately, in milliseconds."""
import json
import statistics
import sys

with open(sys.argv[1]) as f:
    rows = [json.loads(line) for line in f]
for case in sorted({r["case"] for r in rows}):
    names = ["Model", "Target", "Contract"]
    if case.endswith("RuleWithdrawNeverNegative"):
        names.append("Quick")
    names += ["Proof", "Audit"]
    for mode in ("fresh", "reuse"):
        values = []
        for phase in ("cold", "warm1", "warm2"):
            group = [r for r in rows if (r["case"],r["mode"],r["phase"]) == (case,mode,phase)]
            if [r["module"] for r in group] != names:
                raise ValueError("Incomplete pipeline")
            startup = sum(r["launch_ns"] for r in group)
            times = {r["module"]:r["wall_ns"] for r in group}
            values.append([startup+sum(times.values()),startup,*times.values()])
        print(case,mode,["total","launch",*names])
        for label, series in [("first",values[:1]),("warm",values[1:])]:
            print(label,*(round(statistics.median(col)/1e6) for col in zip(*series)))
