import Contract

theorem proved : Contract := by
  intro low high n
  simp only [implementation]
  grind
