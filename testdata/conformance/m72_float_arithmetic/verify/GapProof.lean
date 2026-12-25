import Contract

theorem proved : Contract := by
  intro x y
  have mask : (~~~(9223372036854775808 : BitVec 64)).toNat = 2 ^ 63 - 1 := by decide
  simp only [implementation, Callee0.implementation]
  rw [BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]
