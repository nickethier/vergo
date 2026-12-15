import Model

-- Balanced residue in [-2^31, 2^31).
def Contract : Prop :=
  ∀ x y : Int, implementation x y = (x + y).bmod (2^32)
