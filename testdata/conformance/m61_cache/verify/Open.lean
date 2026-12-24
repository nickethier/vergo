import Model

-- The second result says whether there is an error. The cache is a zero struct
-- where Go returns nil.
def Contract : Prop :=
  ∀ (max : Int),
    (implementation max).2 = decide (max ≤ 0) ∧
    (0 < max → (implementation max).1.f_max = max ∧ (implementation max).1.f_used = 0)
