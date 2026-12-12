import Contract

open Machine

private theorem nextBits (a : GoRecords.uint128) :
    packBits (T_Next.Callee0.implementation a) = packBits a + 1 :=
  Vergo.WordArithmetic.appendAddOne a.f_hi a.f_lo

private theorem prevBits (a : GoRecords.uint128) :
    packBits (T_Prev.Callee1.implementation a) = packBits a - 1 :=
  Vergo.WordArithmetic.appendSubOne a.f_hi a.f_lo

private theorem lowBits (a : GoRecords.uint128) :
    BitVec.ofNat 32 a.f_lo.toNat = (packBits a).setWidth 32 := by
  rw [packBits, BitVec.setWidth_append, dif_pos (by decide)]
  rfl

private theorem zeroBits (a : GoRecords.uint128) :
    a.f_hi ||| a.f_lo = 0 ↔ packBits a = 0 := by
  change a.f_hi ||| a.f_lo = 0#64 ↔ packBits a = 0#128
  rw [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨hi, lo⟩
    simp [packBits, hi, lo]
  · intro h
    replace h := congrArg BitVec.toNat h
    rw [packBits, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq] at h
    change _ = 0 at h
    constructor <;> apply BitVec.eq_of_toNat_eq <;> change _ = 0 <;> omega

private theorem addOneZero (x : BitVec w) : x + 1 = 0 ↔ x = BitVec.allOnes w := by
  change x + 1#w = 0#w ↔ x = BitVec.allOnes w
  rw [← BitVec.eq_sub_iff_add_eq, BitVec.zero_sub, BitVec.neg_one_eq_allOnes]

private theorem packZero : packBits ⟨0, 0⟩ = 0 := rfl

private theorem oneStep (s : State) (e : Event) : pack (step s e) = spec (pack s) e := by
  cases e with
  | on_Next =>
    simp only [step, dispatch, T_Next.implementation, T_Next.Callee1.implementation,
      T_Next.Callee2.implementation, decide_eq_true_eq, apply_ite pack]
    simp only [spec, pack, lowBits, zeroBits, nextBits, packZero]
    by_cases ipv4 : s.f_z = 1
    · have one : (1 : BitVec 128).setWidth 32 = (1 : BitVec 32) := rfl
      simp only [ipv4, ↓reduceIte, BitVec.setWidth_add _ _ (by decide : 32 ≤ 128), one,
        addOneZero]
    · simp only [ipv4, ↓reduceIte, addOneZero]
  | on_Prev =>
    simp only [step, dispatch, T_Prev.implementation, T_Prev.Callee0.implementation,
      T_Prev.Callee2.implementation, decide_eq_true_eq, apply_ite pack]
    simp only [spec, pack, lowBits, zeroBits, prevBits, packZero]
    by_cases ipv4 : s.f_z = 1 <;> simp only [ipv4, ↓reduceIte]

theorem proved : Contract := by
  intro s es
  apply Vergo.Trace.related (R := fun s x => pack s = x) rfl
  intro a b e h
  exact h ▸ oneStep a e
