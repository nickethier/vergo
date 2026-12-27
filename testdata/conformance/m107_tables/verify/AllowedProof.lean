import Contract

theorem proved : Contract := by
  intro start stop
  unfold implementation
  simp only [List.lookup]
  grind
