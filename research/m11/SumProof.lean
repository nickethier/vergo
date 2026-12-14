import Contract

theorem proved : Contract := by
  intro x y
  unfold implementation
  rw [BitVec.toInt_ofInt]
