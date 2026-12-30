import Contract

theorem proved : Contract := by
  intro size tries limit
  simp only [implementation, Callee0.implementation, Callee1.implementation]
  repeat' split
  all_goals simp_all
  all_goals omega
