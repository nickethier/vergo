import Contract

private theorem addByte {n w : Nat} (a : BitVec 8) (b : BitVec n) :
    BitVec.ofNat w (a ++ b).toNat =
      (BitVec.ofNat w b.toNat ||| BitVec.ofNat w a.toNat <<< n) := by
  rw [BitVec.toNat_append, BitVec.ofNat_or, BitVec.or_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem proved : Contract := by
  intro order bs
  unfold implementation
  repeat
    cases bs
    case nil =>
      rw [if_neg (by simp)] <;> rfl
    rename_i x bs
  simp only [List.length_cons]
  repeat rw [if_pos (by omega)]
  apply congrArg Vergo.Outcome.done
  try rw [show min (8 : BitVec 64).toNat 16 = 8 from rfl]
  try rw [show min (8 : BitVec 32).toNat 16 = 8 from rfl]
  repeat rw [← addByte]
  simp
