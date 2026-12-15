import Contract

theorem proved : Contract := by
  intro l enabled bonus
  cases enabled <;> cases bonus <;> simp [implementation, BitVec.add_assoc]
