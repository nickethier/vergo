import Contract

theorem proved : Contract := by
  intro n
  by_cases low : n < 0 <;>
    simp [implementation, Callee0.implementation, Callee1.implementation, Callee2.implementation, low]
