import Model

-- A search has no answer if the next offset still needs inspection.
def search (xs : List (BitVec 8)) (target : Int) : Nat → Int → Option Int
  | 0, _ => none
  | n+1, i =>
    if i ≥ (xs.length : Int) then some (-1)
    else if Vergo.runeAt xs i = target then some i
    else search xs target n (Vergo.nextOffset xs i)

def Contract : Prop :=
  ∀ xs target budget, implementation xs target budget =
    match search xs target budget 0 with
    | none => .exhausted
    | some i => .done i
