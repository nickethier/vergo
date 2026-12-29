import Contract

theorem proved : Contract := by
  intro a b fits
  simp only [indexLimit] at fits
  simp [implementation, BitVec.toInt_ofInt, Int.bmod]
  rw [if_pos (by omega), if_pos (by omega)]
