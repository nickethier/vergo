import Model

-- Without a !, the scan finds nothing.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), (s.length : Int) < indexLimit → s.length < fuel →
    (∀ c ∈ s, c ≠ 33) → implementation s fuel = .done false
