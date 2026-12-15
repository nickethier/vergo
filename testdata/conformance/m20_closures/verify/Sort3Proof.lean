import Contract

theorem proved : Contract := by
  intro a b c desc
  cases desc <;> simp [implementation, Callee0.implementation, Callee0.Callee0.implementation]
  all_goals repeat' split
  all_goals simp_all <;> omega
