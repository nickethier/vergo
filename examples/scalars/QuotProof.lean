import Contract

private theorem zero_divisor (x : Nat) :
    implementation x 0 = .divideByZero := by
  simp [implementation]

theorem proved : Contract := by
  intro x y _ _
  by_cases h : y = 0
  · subst y
    exact zero_divisor x
  · simp [implementation, h]
