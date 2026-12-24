import Contract

private theorem rotates (x : BitVec 64) :
    Callee0.implementation x.toNat 27 = (x.rotateLeft 27).toNat := by
  rw [BitVec.toNat_rotateLeft]
  change (BitVec.ofNat 64 x.toNat <<< 27).toNat ||| x.toNat >>> 37 = _
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem proved : Contract := by
  intro h x
  rw [implementation, ← BitVec.toNat_xor, rotates, BitVec.toNat_add, BitVec.toNat_mul]
  rfl
