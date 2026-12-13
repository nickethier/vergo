import Model

-- The evaluator accepts only 0 and 1 as Boolean words. Branches test nonzero.
def Contract : Prop := ∀ b : Bool,
  implementation b ≤ 1 ∧ (implementation b ≠ 0 ↔ b = true)
