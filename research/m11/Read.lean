import Model

def Contract : Prop :=
  ∀ (xs : List Nat) (i : Int),
    implementation xs i =
      if 0 ≤ i ∧ i < xs.length then some (xs[i.toNat]?.getD 0, true)
      else some (0, false)
