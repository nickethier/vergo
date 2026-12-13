import Contract

theorem proved : Contract := by
  intro required completed passed
  change (if 0 < required then if completed = required then decide (passed = required)
    else false else false) = true ↔ _
  simp
  constructor
  · intro h
    refine ⟨(required - 1).toNat, ?_⟩
    omega
  · rintro ⟨n, h⟩
    omega
