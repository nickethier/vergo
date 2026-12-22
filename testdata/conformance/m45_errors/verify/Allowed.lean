import Model

-- Allowed is true exactly when the helper returns a nil error.
def Contract : Prop :=
  ∀ n, implementation n = true ↔ 0 ≤ n ∧ n ≤ 100
