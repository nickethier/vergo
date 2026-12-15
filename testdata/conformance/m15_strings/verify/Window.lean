import Model

def Contract : Prop :=
  ∀ s i j, implementation s i j =
    if 0 ≤ i ∧ i ≤ j ∧ j ≤ (s.length : Int)
    then .done ((s.drop i.toNat).take (j-i).toNat) else .panic
