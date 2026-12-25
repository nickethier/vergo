import Model

-- Adding a tag twice adds it once.
def Contract : Prop :=
  ∀ (tag : List (BitVec 8)) (fuel : Nat), 1 < fuel → implementation tag fuel = .done 1
