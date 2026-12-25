import Model

-- The unit is what follows the digits at the start. Their bytes are 48 to 57.
def Contract : Prop :=
  ∀ (size : List (BitVec 8)) (fuel : Nat), size.length < fuel →
    implementation size fuel = .done (size.dropWhile fun c => 48 ≤ c.toNat ∧ c.toNat ≤ 57)
