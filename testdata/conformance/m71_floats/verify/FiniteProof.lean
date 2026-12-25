import Contract

private theorem magnitude (x : BitVec 64) :
    (x &&& ~~~9223372036854775808).toNat = x.toNat % 9223372036854775808 := by
  rw [show ~~~(9223372036854775808 : BitVec 64) = 9223372036854775807 from by decide, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

theorem proved : Contract := by
  intro x
  simp only [implementation, Callee0.implementation, Callee1.implementation, Callee1.Callee0.implementation,
    Vergo.Float64.lt, Vergo.Float64.eq, Vergo.Float.lt, Vergo.Float.eq, Vergo.Float.isNaN, Vergo.Float.rank, magnitude]
  simp
  omega
