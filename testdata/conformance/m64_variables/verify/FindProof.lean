import Contract

theorem proved : Contract := by
  intro name
  simp only [implementation]
  repeat' split
  all_goals simp_all
