import Model

-- The loop ends within one visit per byte plus one, and never panics.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (n : Int) (fuel : Nat), s.length < fuel →
    ∃ count, implementation s n fuel = .done count
