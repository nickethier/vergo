import Model

-- One round is a rotation by 27, a multiplication and an addition, all modulo
-- 2^64.
def Contract : Prop :=
  ∀ h x : BitVec 64,
    implementation h.toNat x.toNat =
      ((h ^^^ x).rotateLeft 27 * 11400714785074694791 + 9650029242287828579).toNat
