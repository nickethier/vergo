import Contract

theorem proved : Contract := by
  intro m key fallback
  simp only [implementation]
  cases m.lookup key <;> rfl
