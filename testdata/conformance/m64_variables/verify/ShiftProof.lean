import Contract

theorem proved : Contract := by
  intro l by_
  simp only [implementation]
  generalize (BitVec.ofInt 8 (l + by_)).toInt = key
  split
  · rfl
  · rfl
  · rfl
  · rename_i a b c
    rw [if_neg a, if_neg b, if_neg c]
