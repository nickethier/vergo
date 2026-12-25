import Contract

theorem proved : Contract := by
  intro flag env
  by_cases f : flag = [] <;> by_cases e : env = [] <;>
    simp [implementation, entry, run, step, f, e]
