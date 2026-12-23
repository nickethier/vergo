import Model

-- Ordered is a rule: it holds for every balance and amount.
def Contract : Prop :=
  ∀ (balance n : Int),
    -9223372036854775808 ≤ balance → balance < 9223372036854775808 →
    implementation balance n = true
