import Model

-- The constant is 1.5 milliseconds before, and Go accepts it.
def Contract : Prop :=
  ∀ (n : Int), -4611686018427387904 ≤ n → n < 4611686018427387904 →
    implementation n 10 = .done (n - 1500000) true
