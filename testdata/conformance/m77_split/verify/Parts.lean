import Model

-- A record has one field more than it has colons.
def Contract : Prop :=
  ∀ (record : List (BitVec 8)) (fuel : Nat), record.length < 2147483647 → record.length < fuel →
    implementation record fuel = .done (record.count 58 + 1 : Nat)
