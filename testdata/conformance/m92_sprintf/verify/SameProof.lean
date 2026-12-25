import Contract

theorem proved : Contract := by
  intro a b
  simp [implementation, Vergo.decimal_inj]
