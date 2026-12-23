import Contract

theorem proved : Contract := by
  intro s
  by_cases draft : s = 0
  · subst s; decide
  · by_cases opened : s = 1
    · subst s; decide
    · simp [implementation, Callee0.implementation, draft, opened]
