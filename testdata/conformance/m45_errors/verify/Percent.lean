import Model

-- A nil error means the input was a percentage and gives its complement.
-- A non-nil error always comes with a zero result.
def Contract : Prop :=
  ∀ n, implementation n = if 0 ≤ n ∧ n ≤ 100 then (100 - n, false) else (0, true)
