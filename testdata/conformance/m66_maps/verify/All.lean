import Model

-- All stops at a first name that the map does not have.
def Contract : Prop :=
  ∀ (granted : List (List (BitVec 8) × Bool)) (name : List (BitVec 8)) (names : List (List (BitVec 8))),
    granted.lookup name = none →
      implementation granted (name :: names) 1 = .done false
