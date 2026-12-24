import Model

-- Only zero has no set bit. Its result, 64, is not a bit position.
def Contract : Prop :=
  ∀ x : Nat, if x = 0 then implementation x = 64 else 0 ≤ implementation x ∧ implementation x < 64
