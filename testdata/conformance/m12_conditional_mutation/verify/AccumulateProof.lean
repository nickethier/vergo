import Contract

theorem proved : Contract := by
  intro s other
  unfold implementation
  split
  next =>
    rw [Int.max_eq_right (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    rfl
  next =>
    rw [Int.max_eq_left (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    rfl
