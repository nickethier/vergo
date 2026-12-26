import Contract

theorem proved : Contract := by
  intro s p
  by_cases h : p.length ≤ s.length
  · by_cases hit : s.take p.length = p <;>
      simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
        Vergo.Outcome.bind, h, hit, ge_iff_le]
  · simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
      Vergo.Outcome.bind, h, ge_iff_le]
