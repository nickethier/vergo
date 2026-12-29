import Contract
open Contract

theorem proved : Contract := by
  intro s v i small
  unfold implementation Callee0.implementation
  simp only [List.nil_append, List.take_length, Int.toNat_natCast, Int.toNat_zero, List.drop_zero]
  by_cases ok : 0 ≤ i ∧ i ≤ (s.length : Int)
  · simp [ok, Vergo.Outcome.bind]
  · simp [ok, Vergo.Outcome.bind]
