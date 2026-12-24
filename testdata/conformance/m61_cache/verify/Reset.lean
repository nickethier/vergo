import Model

-- A second map does not change what the cache holds.
def Contract : Prop :=
  ∀ (max n : Int), 0 ≤ max → max < 2 ^ 63 →
    implementation max n = if 0 ≤ n ∧ n ≤ max then (n, true) else (0, false)
