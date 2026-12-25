import Contract

theorem proved : Contract := by
  intro x
  rw [show implementation x = x &&& 9223372036854775807 from rfl, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63
