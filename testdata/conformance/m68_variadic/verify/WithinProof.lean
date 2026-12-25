import Contract

theorem proved : Contract := by
  intro x top
  by_cases a : x < 0
  · simp [implementation, entry, run, step, a]; omega
  by_cases b : 100 < x
  · simp [implementation, entry, run, step, a, b]; omega
  by_cases c : top < x
  · simp [implementation, entry, run, step, a, b, c]; omega
  by_cases d : x = top
  · subst d; simp [implementation, entry, run, step, a, b]
  · simp [implementation, entry, run, step, a, b, c, d]; omega
