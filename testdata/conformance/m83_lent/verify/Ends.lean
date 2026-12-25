import Model

-- The first byte minus the second, or a panic if there are fewer than two.
def Contract : Prop :=
  (∀ (a b : BitVec 8) (rest : List (BitVec 8)),
    implementation (a :: b :: rest) = .done (a - b)) ∧
  (∀ (data : List (BitVec 8)), data.length < 2 → implementation data = .panic)
