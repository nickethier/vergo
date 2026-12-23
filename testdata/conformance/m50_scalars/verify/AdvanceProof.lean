import Contract

theorem proved : Contract := by
  intro j
  obtain ⟨state, tries⟩ := j
  by_cases draft : state = 0
  · subst state; rfl
  · by_cases opened : state = 1
    · subst state; rfl
    · simp [implementation, Callee0.implementation, Callee0.Callee0.implementation, draft, opened]
