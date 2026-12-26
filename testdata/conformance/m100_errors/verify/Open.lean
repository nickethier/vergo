import Model

-- The errors inside a Step and an Entry are found, also through ErrLost.
def Contract : Prop :=
  (∀ n : Int, n < 0 → implementation n = (-1, true, false)) ∧
  implementation 0 = (-1, false, true) ∧
  implementation 1 = (5, false, false) ∧
  implementation 2 = (-1, true, false) ∧
  implementation 3 = (9, false, false) ∧
  ∀ n : Int, 3 < n → implementation n = (-1, false, false)
