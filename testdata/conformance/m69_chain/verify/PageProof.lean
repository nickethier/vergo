import Contract

theorem proved : Contract := by
  intro q page size low
  have valid : ¬ size < 0 := by omega
  simp [implementation, Callee0.implementation, Callee1.implementation, valid]
