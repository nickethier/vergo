import Model

-- Two bytes below 128 are the two numbers of a header.
def Contract : Prop :=
  ∀ (fuel : Nat), 0 < fuel →
    ∀ (a b : BitVec 8) (rest : List (BitVec 8)), a < 128 → b < 128 →
      implementation (a :: b :: rest) fuel = .done ⟨a.setWidth 64, b.setWidth 64⟩ false
