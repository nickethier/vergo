import Contract

theorem proved : Contract := by
  intro a b order
  cases order <;> simp [implementation] <;> omega
