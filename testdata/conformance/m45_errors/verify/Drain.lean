import Model

-- The error is non-nil exactly when the countdown meets a nonzero stop
-- value. The loop needs one visit per step and one to exit.
def Contract : Prop :=
  ∀ (n stop : BitVec 8) (fuel : Nat), n.toNat < fuel →
    implementation n stop fuel =
      if stop ≠ 0 ∧ stop ≤ n then .done stop true else .done 0 false
