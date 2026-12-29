import Contract

theorem proved : Contract := by
  intro units limit
  by_cases h : units ≤ 0 <;> simp [implementation, Callee0.implementation, h]
