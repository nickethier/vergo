import Model

-- Spend is a rule: it holds for every balance and amount.
def Contract : Prop :=
  ∀ (balance n : Int), implementation balance n = true
