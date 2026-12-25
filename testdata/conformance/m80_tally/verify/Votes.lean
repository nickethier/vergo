import Model

-- One vote for the second place.
def Contract : Prop :=
  ∀ (fuel : Nat), 1 < fuel → implementation [1] fuel = .done 11
