import Contract

theorem wrap {x : Int} (low : -2^63 ≤ x) (high : x < 2^63) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem take (x : GoRecords.Account) (n : Int) (hlow : 0 ≤ x.f_limits.f_low)
    (hx : 0 ≤ x.f_balance) (bound : x.f_balance < 2^63) (most : x.f_limits.f_low < 2^63) :
    0 ≤ (Callee0.implementation x n).2.f_balance := by
  simp only [Callee0.implementation]
  rw [wrap (x := x.f_balance - _) (by omega) (by omega)]
  (repeat' split) <;> try exact hx
  rw [wrap (by omega) (by omega)]
  show 0 ≤ x.f_balance - n
  omega

theorem proved : Contract := by
  intro a x n bound most
  have safe := take x n
  rcases h : Callee0.implementation x n with ⟨ok, left⟩
  rw [h] at safe
  simp only [implementation, h]
  (repeat' split) <;> simp_all <;> omega
