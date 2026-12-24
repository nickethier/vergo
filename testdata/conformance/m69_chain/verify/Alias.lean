import Model

-- Alias is a rule: it holds for every number.
def Contract : Prop :=
  ∀ (n : Int), implementation n = true
