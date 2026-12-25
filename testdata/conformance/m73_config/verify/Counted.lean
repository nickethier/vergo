import Model

-- Counted is about methods that test their receiver for nil and change it.
def Contract : Prop :=
  ∀ (n : Int), n < 2 ^ 63 → implementation n = max n 0
