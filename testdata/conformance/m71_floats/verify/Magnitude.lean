import Model

-- The sign bit is cleared and every other bit stays, also for a NaN.
def Contract : Prop :=
  ∀ x : BitVec 64, (implementation x).toNat = x.toNat % 2 ^ 63
