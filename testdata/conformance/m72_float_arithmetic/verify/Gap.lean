import Model

-- The result is the difference without its sign.
def Contract : Prop :=
  ∀ x y, (implementation x y).toNat = (Vergo.Float64.sub x y).toNat % 2 ^ 63
