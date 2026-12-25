import Contract

theorem proved : Contract := by
  intro granted name names missing
  simp [implementation, entry, run, step, missing]
