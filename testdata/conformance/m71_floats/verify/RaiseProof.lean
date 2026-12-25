import Contract

theorem proved : Contract := by
  intro r x
  by_cases larger : Vergo.Float64.lt r.f_High x <;> simp [implementation, larger]
