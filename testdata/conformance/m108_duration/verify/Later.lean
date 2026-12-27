import Model

-- The constant is 90 minutes, and Go accepts it. Ten visits of each loop are enough.
def Contract : Prop :=
  ∀ (n : Int), -4611686018427387904 ≤ n → n < 4611686018427387904 →
    implementation n 10 = .done (n + 5400000000000) true
