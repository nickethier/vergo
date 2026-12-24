import Model

-- The bits below the sign are smaller than those of infinity.
def Contract : Prop :=
  ∀ x : BitVec 64, implementation x = true ↔ x.toNat % 2 ^ 63 < 0x7ff0000000000000
