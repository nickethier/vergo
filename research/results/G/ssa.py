"""Symbolically inline B's acyclic SSA edges into C's Code. Only for K1."""
import json, sys

def require(ok):
    if not ok:
        raise ValueError("unsupported K1 SSA")

def lower(fn):
    require(fn["Inputs"] == ["c:uint64", "u:uint64", "r:uint64"])
    blocks = fn["Blocks"]
    def visit(idx, env, args, seen):
        require(idx not in seen)
        block = blocks[idx]
        require(block["ID"] == idx)
        local = env.copy()
        for param, value in zip(block["Params"] or [], args, strict=True):
            local[param["Def"]] = value
        def edge(i):
            e = block["Edges"][i]
            actual = [local[x] for x in e["Arguments"] or []]
            return visit(e["Target"], local, actual, seen | {idx})
        *ops, term = block["Ops"]
        for op in ops:
            x, y = (local[a] for a in op["Operands"])
            k = op["Kind"]
            if k in ("<=", ">"):
                v = (k, x, y)
            else:
                name = {"+":"add", "-":"sub"}[k]
                require(op["Type"] == "uint64")
                v = f"(.{name} {x} {y})"
            local[op["Def"]] = v
        if term["Kind"] == "Jump":
            return edge(0)
        v = local[term["Operands"][0]]
        if term["Kind"] == "Return":
            if v is False:
                return ".retFalse"
            k,x,y = v
            require(k == "<=")
            return f"(.retLE {x} {y})"
        require(term["Kind"] == "If")
        k,x,y = v
        i = int(k == ">")
        return f"(.branchLE {x} {y} {edge(i)} {edge(1-i)})"
    env = dict(zip("cur", ["(.arg .a)", "(.arg .b)", "(.arg .c)"]))
    return visit(0, {**env,"false:bool":False}, [], set())

print("import Semantics\nopen Vergo")
for name, expected in [("Fits","fitIR"), ("FitsRewrite","fitIR"), ("FitsWrap","wrapIR")]:
    with open(sys.argv[1]+"/"+name+".json") as f:
        program = lower(json.load(f))
    print(f"def {name} : Code := {program}")
    print(f"theorem {name}_shape : {name} = {expected} := by rfl")
    if expected == "fitIR":
        print(f"theorem {name}_ok (c u r : Word) : run (args c u r) {name} = .flag true ↔ capacity c u r := fits_direct c u r")
print("""example : run (args 100 90 18446744073709551615) FitsWrap = .flag true ∧
    ¬ capacity 100 90 18446744073709551615 := by unfold capacity; decide
#print axioms Fits_ok
#print axioms FitsRewrite_ok""")
