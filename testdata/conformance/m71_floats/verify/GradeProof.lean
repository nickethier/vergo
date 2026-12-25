import Contract

theorem proved : Contract := by
  intro r
  simp only [implementation, Vergo.Float32.eq, Vergo.Float.eq, Vergo.Float.isNaN, Vergo.Float.rank,
    BitVec.toNat_eq]
  repeat' split
  all_goals simp_all <;> omega
