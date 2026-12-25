import Model

-- The method value keeps n, although the code changes c.n to 7 before the call.
def Contract : Prop :=
  ∀ n x : Int, 0 ≤ n → n ≤ 1000 → 0 ≤ x → x ≤ 1000 →
    implementation n x = (n + x) * 100 + 7
