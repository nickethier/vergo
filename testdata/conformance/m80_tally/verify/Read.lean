import Model

-- The sum of the first two bytes, or a panic if there are fewer.
def Contract : Prop :=
  ∀ (fuel : Nat), 1 < fuel →
    (∀ (a b : BitVec 8) (rest : List (BitVec 8)),
      implementation (a :: b :: rest) fuel = .done (a + b)) ∧
    (∀ (data : List (BitVec 8)), data.length < 2 → implementation data fuel = .panic)
