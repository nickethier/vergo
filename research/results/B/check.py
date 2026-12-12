"""Small independent consumer of this spike's SSA JSON subset, not a Go runtime."""
import bisect
import itertools
import json
from pathlib import Path
import sys


def load(name):
    return json.loads((Path(sys.argv[1]) / (name + ".json")).read_text())


vectors = []


def run(f, *args, sequential=False):
    result = interpret(f, *args, sequential=sequential)
    if not sequential:
        inputs = [args[1], *args[0]] if f["Name"] == "LowerBound" else args
        vectors.append(dict(Name=f["Name"], Args=inputs, Out=list(map(int, result))))
    return result


def interpret(f, *args, sequential=False):
    env = {s.split(":")[0]: x for s, x in zip(f["Inputs"], args, strict=True)}

    def read(v):
        if v == "false:bool":
            return False
        if ":" in v:
            return int(v.split(":")[0])
        return env[v]

    b = f["Blocks"][0]
    for _ in range(1024):
        for op in b["Ops"]:
            kind = op["Kind"]
            refs = op.get("Operands", [])
            if kind == "Return":
                return tuple(map(read, refs))
            if kind == "Jump":
                edge = b["Edges"][0]
                break
            if kind == "If":
                edge = b["Edges"][0 if read(refs[0]) else 1]
                break
            if kind == "Call" and refs[0] == "len":
                v = len(read(refs[1]))
            elif kind == "*" and len(refs) == 1:
                xs, i = read(refs[0])
                v = xs[i]
            else:
                x, y = map(read, refs)
                if kind == "IndexAddr":
                    assert 0 <= y < len(x)
                    v = (x, y)
                else:
                    v = {"<": lambda: x < y, ">": lambda: x > y,
                         "<=": lambda: x <= y, "!=": lambda: x != y,
                         "/": lambda: x // y, "+": lambda: x + y,
                         "-": lambda: x - y}[kind]()
            if op["Type"] == "uint8":
                v %= 256
            if op["Type"] == "uint64":
                v %= 2**64
            if op["Type"] == "int":
                assert 0 <= v < 2**63  # K4's tested domain
            env[op["Def"]] = v
        else:
            raise ValueError("missing terminator")
        b = f["Blocks"][edge["Target"]]
        pairs = zip(b["Params"] or [], edge["Arguments"] or [], strict=True)
        updates = {}
        for p, ref in pairs:
            if sequential:
                env[p["Def"]] = read(ref)
            else:
                updates[p["Def"]] = read(ref)
        env.update(updates)
    raise TimeoutError("inconclusive")


if not __debug__:
    raise RuntimeError("requires enabled assertions")
fits, guard, swap, total, search = map(load, ["Fits", "Guard", "Swap", "Sum8", "LowerBound"])
limits = (0, 1, 2, 90, 100, 2**64 - 1)
for c, u, r in itertools.product(limits, repeat=3):
    assert run(fits, c, u, r) == (u+r <= c,)
for n, d in itertools.product(limits, repeat=2):
    assert run(guard, n, d) == (d != 0 and n//d > 0,)
for n in range(256):
    assert run(total, n) == (n*(n-1)//2 % 256,)
    assert run(swap, 2, 3, n) == ((3, 2) if n % 2 else (2, 3))
wrong = run(swap, 2, 3, 1, sequential=True)
assert wrong == (3, 3)
cases = 0
for n in range(6):
    for xs in itertools.combinations_with_replacement(limits, n):
        for key in limits:
            assert run(search, xs, key) == (bisect.bisect_left(xs, key),)
            cases += 1
print(f"Fits 216, Guard 36, Sum8 256, Swap 256, LowerBound {cases} passed")
print("Sequential edge update mutant gave", wrong, "instead of (3, 2)")

Path(sys.argv[2]).write_text(json.dumps(vectors))
