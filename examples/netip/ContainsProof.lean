import Contract

open GoRecords CIDR IPv6Mask

private theorem xor_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

-- Equal mapped upper halves keep the shifted host comparison confined to the IPv4 payload.
private theorem ipv4_word {x y : BitVec 64} (bits : Nat)
    (hupper : x >>> (32 : Nat) = y >>> (32 : Nat)) :
    ((x ^^^ y) >>> (32 - bits)).setWidth 32 = 0 ↔
      SamePrefix bits (x.setWidth 32) (y.setWidth 32) := by
  constructor
  · intro h i hi
    have hbit := congrArg (fun b : BitVec 32 => b.getLsbD (i.val - (32 - bits))) h
    have hil := i.isLt
    have hidx : i.val - (32 - bits) < 32 := by omega
    have hsum : 32 - bits + (i.val - (32 - bits)) = i.val := by omega
    simp [hidx, hsum] at hbit
    simpa [hil] using hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
    by_cases hj : 32 - bits + i < 32
    · have hbit := h ⟨32 - bits + i, hj⟩ (by change 32 - bits ≤ 32 - bits + i; omega)
      simpa [hj] using hbit
    · have hbit := congrArg (fun b : BitVec 64 => b.getLsbD (32 - bits + i - 32)) hupper
      have hsum : 32 + (32 - bits + i - 32) = 32 - bits + i := by omega
      simpa [hsum] using hbit

private theorem masked_xor {w bits : Nat} {x y mask : BitVec w}
    (hmask : ∀ i, i < w → mask.getLsbD i = decide (w - bits ≤ i)) :
    (x ^^^ y) &&& mask = 0#w ↔ SamePrefix bits x y := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h i hi
    have hb := h i.val i.isLt
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
      hmask i.val i.isLt, hi, decide_true, Bool.and_true, xor_false_iff] using hb
  · intro h i hi
    by_cases hr : w - bits ≤ i
    · have hb := h ⟨i, hi⟩ hr
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        hmask i hi, hr, decide_true, Bool.and_true, xor_false_iff]
      exact hb
    · simp [hmask i hi, hr]

private theorem signed_small {w : Nat} (hw : 16 ≤ w) (x : Int)
    (hl : -256 ≤ x) (hu : x ≤ 256) : (BitVec.ofInt w x).toInt = x := by
  have hp : 2 ^ 15 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound : (32768 : Int) ≤ 2 ^ (w - 1) := by
    change ((2 ^ 15 : Nat) : Int) ≤ (2 : Int) ^ (w - 1)
    have h := Int.ofNat_le.mpr hp
    rw [Int.natCast_pow 2 (w - 1)] at h
    exact h
  exact BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)

private theorem signed_low_six {w : Nat} (hw : 16 ≤ w) {n : Nat} (hn : n ≤ 32) :
    (BitVec.ofInt w (n : Int) &&& BitVec.ofInt w 63).toInt = (n : Int) := by
  have hp : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  suffices h : BitVec.ofInt w (n : Int) &&& BitVec.ofInt w 63 = BitVec.ofInt w (n : Int) by
    rw [h, signed_small hw _ (by omega) (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.ofInt_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ w by omega), Nat.mod_eq_of_lt (show 63 < 2 ^ w by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

private theorem signed_ipv4_shift {w : Nat} (hw : 16 ≤ w) {n : Nat} (hn : n ≤ 32) :
    ((BitVec.ofInt w (BitVec.ofInt w (32 - (n : Int))).toInt &&&
      BitVec.ofInt w 63).toInt) = (32 - n : Nat) := by
  rw [signed_small hw _ (by omega) (by omega)]
  have h : (32 : Int) - (n : Int) = ((32 - n : Nat) : Int) := by omega
  rw [h, signed_low_six hw (by omega)]

private theorem prefix_bits (p : Prefix) (h : 0 < p.f_bitsPlusOne.toNat) :
    Callee4.implementation p = (p.f_bitsPlusOne.toNat - 1 : Nat) := by
  unfold Callee4.implementation
  rw [uint8ToInt (by decide), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  omega

private def maskWords (bits : Nat) : uint128 :=
  ⟨~~~(BitVec.allOnes 64 >>> bits), BitVec.allOnes 64 <<< (128 - bits)⟩

private theorem mask_done (bits : Nat) (h : bits ≤ 128) :
    Callee6.implementation (bits : Int) = .done (maskWords bits) := by
  unfold Callee6.implementation
  rw [signed_small]
  · have hb : (128 : Int) - (bits : Int) = (128 - bits : Nat) := by omega
    rw [hb]
    simp only [Int.natCast_nonneg, if_pos, Int.toNat_natCast, shiftLeftOrZero]
    rfl
  · decide
  · omega
  · omega

private theorem zero_words {hi lo : BitVec 64} :
    hi ||| lo = 0#64 ↔ hi ++ lo = 0#128 := by
  rw [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi'
    · have hb := congrArg (fun v : BitVec 128 => v.getLsbD (i + 64)) h
      change (hi ++ lo).getLsbD (i + 64) = (0#128).getLsbD (i + 64) at hb
      simpa only [BitVec.getLsbD_append, if_neg (show ¬ i + 64 < 64 by omega),
        Nat.add_sub_cancel, BitVec.getLsbD_zero] using hb
    · have hb := congrArg (fun v : BitVec 128 => v.getLsbD i) h
      change (hi ++ lo).getLsbD i = (0#128).getLsbD i at hb
      simpa only [BitVec.getLsbD_append, if_pos hi', BitVec.getLsbD_zero] using hb

private theorem ipv6_test (p a : Addr) (bits : Nat) (h : bits ≤ 128) :
    Callee8.implementation
        (Callee7.implementation (Callee5.implementation a.f_addr p.f_addr) (maskWords bits)) =
      true ↔ SamePrefix bits (ipv6 p) (ipv6 a) := by
  simp only [Callee8.implementation, Callee7.implementation, Callee5.implementation,
    decide_eq_true_eq]
  change _ ||| _ = 0#64 ↔ _
  rw [zero_words, ← BitVec.and_append, ← BitVec.xor_append]
  change (ipv6 a ^^^ ipv6 p) &&&
    ((maskWords bits).f_hi ++ (maskWords bits).f_lo) = 0#128 ↔ _
  rw [BitVec.xor_comm, show (maskWords bits).f_hi ++ (maskWords bits).f_lo = topMask bits
    from split_mask bits h]
  exact masked_xor (getLsbD_topMask bits)

theorem proved : Contract := by
  intro p a hp ha
  by_cases hpos : 0 < p.f_bitsPlusOne.toNat
  · have hv : Callee0.implementation p = true := by
      simpa [Callee0.implementation, BitVec.lt_def] using hpos
    have hbits := prefix_bits p hpos
    rcases hp.2 hpos with ⟨hp4, hb4⟩ | ⟨hp6, hb6⟩
    · by_cases ha4 : a.f_z = 1
      · let n := p.f_bitsPlusOne.toNat - 1
        have hn : n ≤ 32 := by dsimp [n]; omega
        have hu := ((hp.1 hp4).2).trans ((ha ha4).2).symm
        have he : implementation p a = .done
            (decide (((a.f_addr.f_lo ^^^ p.f_ip.f_addr.f_lo) >>> (32 - n)).setWidth 32 = 0)) := by
          unfold implementation
          simp only [hv, Callee1.implementation, Callee2.implementation,
            Callee3.implementation, hp4, ha4, Nat.one_ne_zero, if_pos, if_neg,
            not_false_eq_true, decide_true, hbits]
          rw [signed_ipv4_shift]
          · simp
            rfl
          · decide
          · exact hn
        refine ⟨_, he, ?_⟩
        rw [decide_eq_true_eq, BitVec.xor_comm, ipv4_word n hu]
        simp [InPrefix, hpos, hp4, ha4, ipv4, n]
      · by_cases ha0 : a.f_z = 0 <;> by_cases ha6 : a.f_z = 2 <;>
          exact ⟨false, by simp [implementation, hv, Callee1.implementation,
            Callee2.implementation, hp4, ha4, ha0, ha6], by simp [InPrefix, hp4, ha4]⟩
    · by_cases ha6 : a.f_z = 2
      · let n := p.f_bitsPlusOne.toNat - 1
        have hn : n ≤ 128 := by dsimp [n]; omega
        have hmask := mask_done n hn
        change Callee6.implementation ((p.f_bitsPlusOne.toNat - 1 : Nat) : Int) = _ at hmask
        refine ⟨Callee8.implementation
          (Callee7.implementation (Callee5.implementation a.f_addr p.f_ip.f_addr)
            (maskWords n)), ?_, ?_⟩
        · simp [implementation, hv, Callee1.implementation, Callee2.implementation,
            Callee3.implementation, hp6, ha6, hbits, hmask, Vergo.Outcome.bind]
        · simpa [InPrefix, hpos, hp6, ha6, n] using ipv6_test p.f_ip a n hn
      · by_cases ha0 : a.f_z = 0 <;> by_cases ha4 : a.f_z = 1 <;>
          exact ⟨false, by simp [implementation, hv, Callee1.implementation,
            Callee2.implementation, hp6, ha4, ha0, ha6], by simp [InPrefix, hp6, ha6]⟩
  · have hv : Callee0.implementation p = false := by
      simpa [Callee0.implementation, BitVec.lt_def] using hpos
    exact ⟨false, by simp [implementation, hv], by simp [InPrefix, hpos]⟩
