import Contract

theorem proved : Contract := by
  intro j
  by_cases draft : j.f_State = 0 <;> by_cases opened : j.f_State = 1 <;>
    simp [implementation, Callee0.implementation, draft, opened]
