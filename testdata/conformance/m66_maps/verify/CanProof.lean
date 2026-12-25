import Contract

theorem proved : Contract := by
  constructor
  · intro role by_; rfl
  · intro levels role
    have h : BitVec.ofInt 8 256 = 0#8 := by decide
    simp only [implementation, h, BitVec.add_zero]
