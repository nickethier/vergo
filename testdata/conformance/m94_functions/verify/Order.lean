import Model

-- The three calls of next run from left to right, also the one that is an
-- argument of the function that makes a function.
def Contract : Prop :=
  ∀ n : Int, 0 ≤ n → n ≤ 1000 →
    implementation n = (n + 1) * 10000 + ((n + 2) * 10 + (n + 3)) * 10
