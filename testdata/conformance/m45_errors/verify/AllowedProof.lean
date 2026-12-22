import Contract

theorem proved : Contract := by
  intro n
  by_cases low : n < 0
  · simp [implementation, Callee0.implementation, low] <;> omega
  · by_cases high : n > 100
    · simp [implementation, Callee0.implementation, low, high] <;> omega
    · simp [implementation, Callee0.implementation, low, high] <;> omega
