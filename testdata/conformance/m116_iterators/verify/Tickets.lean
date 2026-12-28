import Model

-- The two functions count on their own, and next goes up with every call.
def Contract : Prop :=
  ∀ n : Int, 0 ≤ n → n ≤ 1000 →
    implementation n = (n + 1) * 100 + (n + 2) * 10 + 1
