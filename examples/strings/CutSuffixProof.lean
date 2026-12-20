import Contract

theorem proved : Contract := by
  intro s p bound
  unfold Target.intLimit at bound
  by_cases h : p.length ≤ s.length
  · unfold implementation Callee0.implementation Callee0.Callee0.implementation
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    have sub : (s.length : Int) - p.length = ((s.length - p.length : Nat) : Int) := by omega
    rw [sub]
    by_cases hit : s.drop (s.length - p.length) = p <;>
      simp [Vergo.Outcome.bind, h, hit, ge_iff_le]
  · simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
      Vergo.Outcome.bind, h, ge_iff_le]
