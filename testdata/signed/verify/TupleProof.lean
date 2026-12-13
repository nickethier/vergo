import Contract

theorem proved : Contract := by
  intro required completed passed flag
  simp [implementation, Callee0.implementation, Callee0.Callee0.implementation,
    Callee1.implementation]
  constructor
  · intro h
    refine ⟨(required - 1).toNat, ?_⟩
    omega
  · rintro ⟨n, h⟩
    omega
