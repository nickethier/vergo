import Contract

attribute [local grind =] BitVec.toInt_ofInt Int.bmod

theorem wrap {x : Int} (low : -2^63 ≤ x) (high : x < 2^63) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem take (x : GoRecords.Account) (n : Int) (hopen : x.f_closed = false)
    (hlow : 0 ≤ x.f_limits.f_low) (hn : 0 < n) (hfits : n ≤ x.f_balance - x.f_limits.f_low)
    (hx : x.f_balance < 2^63) :
    Callee0.implementation x n =
      (true, { x with f_balance := x.f_balance - n, f_takes := x.f_takes + 1 }) := by
  simp only [Callee0.implementation, hopen]
  rw [wrap (by omega) (by omega), wrap (by omega) (by omega)]
  simp [show ¬n ≤ 0 by omega, show ¬x.f_balance - x.f_limits.f_low < n by omega]

theorem put (x : GoRecords.Account) (n : Int) (low : -2^63 ≤ x.f_balance + n)
    (high : x.f_balance + n < 2^63) :
    Callee1.implementation x n = { x with f_balance := x.f_balance + n } := by
  simp only [Callee1.implementation]
  rw [wrap low high]

theorem proved : Contract := by
  intro a b x y n ha hb hopen hlow hn hfits hx hy hsum
  simp only [implementation, take x n hopen hlow hn hfits hx]
  by_cases h : a = b
  · subst h
    rw [put _ _ (by simp; omega) (by simp; omega)]
    simp_all
  · rw [put y n (by omega) (by omega)]
    simp_all
