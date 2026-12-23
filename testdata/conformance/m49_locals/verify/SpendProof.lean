import Contract

theorem take (a : GoRecords.Account) (n : Int)
    (low : -9223372036854775808 ≤ a.f_balance) (high : a.f_balance < 9223372036854775808) :
    Callee0.implementation a n =
      if 0 < n ∧ n ≤ a.f_balance then (true, { a with f_balance := a.f_balance - n }) else (false, a) := by
  unfold Callee0.implementation
  by_cases p : n ≤ 0
  · rw [if_pos p, if_neg (by omega)]
  · by_cases q : n > a.f_balance
    · rw [if_neg p, if_pos q, if_neg (by omega)]
    · rw [if_neg p, if_neg q, if_pos (by omega)]
      congr 2
      simp only [BitVec.toInt_ofInt, Int.bmod]
      omega

theorem proved : Contract := by
  intro balance n m low high
  simp only [implementation, Callee1.implementation]
  rw [take _ n low high]
  by_cases p : 0 < n ∧ n ≤ balance
  · simp only [p, and_self, ↓reduceIte]
    rw [take _ m (by simp only; omega) (by simp only; omega)]
    simp only
    split <;> rfl
  · simp only [p, ↓reduceIte]
    rw [take _ m low high]
    simp only
    split <;> rfl
