import Model

-- A byte below 128 is a number on its own. An empty message is an error.
def Contract : Prop :=
  ∀ (fuel : Nat), 0 < fuel →
    (∀ (b : BitVec 8) (rest : List (BitVec 8)), b < 128 →
      implementation (b :: rest) fuel = .done (b.setWidth 64) false) ∧
    implementation [] fuel = .done 0 true
