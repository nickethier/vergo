import Contract

theorem proved : Contract := by
  intro n
  constructor
  · intro negative
    simp [implementation, show ¬ 0 ≤ n by omega]
  · intro enough
    simp [implementation, enough]
