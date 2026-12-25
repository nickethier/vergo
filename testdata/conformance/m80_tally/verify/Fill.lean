import Model

-- Without a !, the struct counts each byte as good.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), (s.length : Int) < indexLimit → s.length < fuel →
    (∀ c ∈ s, c ≠ 33) → implementation s fuel = .done ⟨s.length, 0, false⟩
