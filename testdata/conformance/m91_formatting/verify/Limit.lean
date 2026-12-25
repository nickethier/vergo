import Model

-- Limit panics exactly when the number is out of range.
def Contract : Prop :=
  ∀ n : Int, implementation n = if 0 ≤ n ∧ n ≤ 100 then .done n else .panic
