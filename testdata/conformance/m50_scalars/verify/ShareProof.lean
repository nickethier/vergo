import Contract

theorem proved : Contract := by
  intro c n low high
  simp only [implementation]
  split
  · rfl
  · rename_i pos
    have size : (Int.tdiv c n).natAbs ≤ c.natAbs := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_self _ _
    have most : 0 ≤ c → 0 ≤ Int.tdiv c n := fun h => Int.tdiv_nonneg h (by omega)
    have least : c ≤ 0 → Int.tdiv c n ≤ 0 := fun h => by
      have := Int.tdiv_nonneg (show 0 ≤ -c by omega) (show 0 ≤ n by omega)
      rw [Int.neg_tdiv] at this
      omega
    rw [if_pos (by omega), BitVec.toInt_ofInt, Int.bmod_def]
    congr 2
    split <;> omega
