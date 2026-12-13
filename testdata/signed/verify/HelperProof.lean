import Contract

theorem proved : Contract := by
  intro required completed passed
  simp [implementation, Callee0.implementation]
  constructor
  · intro h
    refine ⟨(required - 1).toNat, ?_⟩
    omega
  · rintro ⟨n, h⟩
    omega
