import Contract

theorem proved : Contract := by
  intro x
  unfold implementation
  rw [BitVec.toNat_ofInt]
  rfl
