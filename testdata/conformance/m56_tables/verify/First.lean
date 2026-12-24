import Model

-- An empty string gives U+FFFD and no bytes. An ASCII character is itself.
def Contract : Prop :=
  implementation [] = .done (65533, 0) ∧
  ∀ (b : BitVec 8) (rest : List (BitVec 8)), b < 128 →
    implementation (b :: rest) = .done (b.toNat, 1)
