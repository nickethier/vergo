import Contract

theorem proved : Contract := by
  intro s p cost
  cases frozen : s.f_Frozen <;> cases enabled : p.f_Enabled <;>
    simp [implementation, Callee0.implementation, frozen, enabled]
  by_cases allowed : cost ≤ p.f_Limit
  · by_cases affordable : cost ≤ s.f_Remaining
    · simp [allowed, affordable, BitVec.not_lt.mpr affordable]
    · simp [allowed, affordable]
  · simp [allowed]
