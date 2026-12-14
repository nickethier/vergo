import Model

def Contract : Prop :=
  ∀ (xs : List Nat) (i : Int),
    if 0 ≤ i ∧ i < xs.length then
      ∃ ys, implementation xs i = some ys ∧ ys.length = xs.length ∧
        ∀ k : Nat, ys[k]? = if k = i.toNat then some (xs[k]?.getD 0 ^^^ 1) else xs[k]?
    else implementation xs i = none
