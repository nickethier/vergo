import Model

-- Both limits apply: 0 to 100, and below top.
def Contract : Prop :=
  ∀ x top : Int,
    implementation x top 3 = .done (decide (0 ≤ x ∧ x ≤ 100 ∧ x < top))
