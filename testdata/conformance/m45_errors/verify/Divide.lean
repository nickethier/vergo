import Model

-- The second result is true exactly when the returned error is non-nil.
def Contract : Prop :=
  ∀ x y, ∃ quotient failed, implementation x y = .done (quotient, failed) ∧
    (failed = true ↔ y = 0) ∧ (failed = false → quotient = x / y)
