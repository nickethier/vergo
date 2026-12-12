import Contract

theorem proved : Contract := by
  intro q n
  unfold implementation
  split <;> simp_all
