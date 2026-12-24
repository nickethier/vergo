import Model

-- Fits is a rule: it holds for every size and both amounts.
def Contract : Prop :=
  ∀ (max a b : Int), max < 2 ^ 63 → implementation max a b = true
