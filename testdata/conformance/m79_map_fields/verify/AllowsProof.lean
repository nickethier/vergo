import Contract

theorem proved : Contract := by
  intro c name n
  cases h : c.f_Limits.lookup name with
  | none => simp [implementation, h]
  | some l => cases hard : l.f_Hard <;> simp [implementation, h, hard]
