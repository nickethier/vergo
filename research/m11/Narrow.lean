import Model

-- Take the least nonnegative residue even for negative inputs.
def Contract : Prop :=
  ∀ x : Int, implementation x = (x % 256).toNat
