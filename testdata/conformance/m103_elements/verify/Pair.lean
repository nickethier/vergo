import Model

-- The first account gets both numbers and the second only y.
def Contract : Prop :=
  ∀ (x y : Int), -1073741824 ≤ x → x < 1073741824 → -1073741824 ≤ y → y < 1073741824 →
    implementation x y = .done (x + y, y)
