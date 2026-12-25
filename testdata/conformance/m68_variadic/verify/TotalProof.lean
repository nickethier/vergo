import Contract

theorem proved : Contract := by
  intro a b
  have h : a + b + -1 + b = a + 2 * b - 1 := by omega
  simp [implementation, entry, run, step, indexLimit, h]
