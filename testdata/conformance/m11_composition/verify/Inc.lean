import Model

-- The explicit result comes from the input. Only the indexed cell changes.
def Contract : Prop :=
  ∀ (xs : List Nat) (i : Int) (d : Nat),
    if 0 ≤ i ∧ i < xs.length then
      ∃ old ys, implementation xs i d = some (old, ys) ∧
        xs[i.toNat]? = some old ∧ ys.length = xs.length ∧
        ∀ k : Nat, ys[k]? = if k = i.toNat then some ((old + d) % (2^64)) else xs[k]?
    else implementation xs i d = none
