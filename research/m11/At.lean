import Model

def Contract : Prop :=
  ∀ (xs : List Nat) (i : Int),
    implementation xs i = if i < 0 then none else xs[i.toNat]?
