import Model

-- Keeps is a rule: it holds for every limit, use and amount.
def Contract : Prop :=
  ∀ (max used n : BitVec 64), implementation max used n = true
