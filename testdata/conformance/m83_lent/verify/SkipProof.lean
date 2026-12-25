import Contract

theorem proved : Contract := by
  intro c n
  unfold implementation
  split
  · simp
  · split <;> simp
