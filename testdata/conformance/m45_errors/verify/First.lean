import Model

-- First never panics. Its error is non-nil exactly for an empty slice.
def Contract : Prop :=
  implementation [] = some (0, true) ∧
  ∀ x rest, implementation (x :: rest) = some (x, false)
