import Contract

theorem proved : Contract := by
  intro a n high
  simp only [implementation]
  split
  · rename_i h
    obtain ⟨opened, positive, covered⟩ := h
    have same : (BitVec.ofInt 64 (a.f_Balance - n)).toInt = a.f_Balance - n := by
      rw [BitVec.toInt_ofInt, Int.bmod_def]
      split <;> omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), same]
  · rename_i h
    by_cases opened : a.f_State = 0
    · by_cases positive : n ≤ 0
      · simp [opened, positive]
      · have over : n > a.f_Balance := by omega
        simp [opened, positive, over]
    · simp [opened]
