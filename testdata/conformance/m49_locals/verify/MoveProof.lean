import Contract

theorem word (x : Int) (low : -9223372036854775808 ≤ x) (high : x < 9223372036854775808) :
    (BitVec.ofInt 64 x).toInt = x := by
  simp only [BitVec.toInt_ofInt, Int.bmod]
  omega

theorem proved : Contract := by
  intro source target n high low positive enough room
  have small := (target.f_used[0] + 1).isLt
  have count : ((target.f_used[0] + 1).toNat : Int).bmod 18446744073709551616 = (target.f_used[0] + 1).toNat := by
    simp only [Int.bmod]
    omega
  have a := word (9223372036854775807 - n) (by omega) (by omega)
  have b := word (source.f_balance - n) (by omega) (by omega)
  have c := word (target.f_balance + n) (by omega) (by omega)
  have d := word (target.f_balance + n + (target.f_used[0] + 1).toNat) (by omega) (by omega)
  have p : ¬ target.f_balance > 9223372036854775807 - n := by omega
  have q : ¬ n ≤ 0 := by omega
  have r : ¬ n > source.f_balance := by omega
  simp [implementation, Callee0.implementation, Callee1.implementation, Vergo.Outcome.bind,
    a, b, c, p, q, r, count, d, -BitVec.toInt_ofInt,
    -BitVec.toNat_add, -BitVec.ofNat_eq_ofNat]
