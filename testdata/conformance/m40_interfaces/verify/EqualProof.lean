import Contract

theorem proved : Contract := by
  intro a b p
  cases p <;> simp [implementation]
