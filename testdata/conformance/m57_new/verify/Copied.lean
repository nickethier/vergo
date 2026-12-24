import Model

-- With changes a copy, so the original keeps its balance.
def Contract : Prop :=
  ∀ (balance n : Int),
    -9223372036854775808 < n → n < 9223372036854775808 →
    implementation balance n = .done (max balance 0, n - 1)
