import Contract

theorem proved : Contract := by
  intro c
  simp [implementation]
  constructor
  · intro h
    refine ⟨(c.f_Required - 1).toNat, ?_⟩
    omega
  · rintro ⟨n, h⟩
    omega
