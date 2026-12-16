import Contract

private theorem widen {w : Nat} (hw : 32 ≤ w) (i : BitVec 8) :
    (BitVec.ofNat w i.toNat).toInt = i.toNat := by
  have big : 2^32 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have eq : (BitVec.ofNat w i.toNat).toNat = i.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [eq]; omega), eq]

private theorem window (xs : List (BitVec 64)) (key : BitVec 64) (a b cut lo hi : BitVec 8)
    (left : lo.toNat ≤ cut.toNat) (right : cut.toNat ≤ hi.toNat)
    (bound : hi.toNat ≤ xs.length)
    (part : ∀ i : Nat, lo.toNat ≤ i → i < hi.toNat →
      ((xs[i]?).getD 0 < key ↔ i < cut.toNat)) :
    ∃ visits : Nat, 0 < visits ∧ visits ≤ hi.toNat - lo.toNat + 1 ∧
      ∀ fuel, run xs key a b fuel key lo hi =
        if fuel < visits then .exhausted else .done cut := by
  by_cases stop : lo ≥ hi
  · have ge : hi.toNat ≤ lo.toNat := stop
    have eq : lo = cut := BitVec.eq_of_toNat_eq (by omega)
    refine ⟨1, by omega, by omega, ?_⟩
    intro f
    cases f with
    | zero => rfl
    | succ => rw [run, step, if_pos stop]; simp [eq]
  have less : lo.toNat < hi.toNat := Nat.lt_of_not_ge stop
  let m := lo + ((hi - lo) >>> (1 : Nat))
  have delta : ((hi - lo) >>> (1 : Nat)).toNat = (hi.toNat - lo.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (show lo ≤ hi from Nat.le_of_lt less), Nat.shiftRight_eq_div_pow]
  have mid : m.toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
    unfold m
    rw [BitVec.toNat_add_of_lt (by omega), delta]
  have inc : (m+1).toNat = m.toNat + 1 := BitVec.toNat_add_of_lt (by change m.toNat + 1 < 256; omega)
  have safe : (0 : Int) ≤ m.toNat ∧ (m.toNat : Int) < xs.length := by omega
  by_cases lt : m.toNat < cut.toNat
  · obtain ⟨v, hv, size, exactFuel⟩ := window xs key a b cut (m+1) hi
      (by omega) right bound (fun i l h => part i (by omega) h)
    refine ⟨v+1, by omega, by omega, ?_⟩
    have test := (part m.toNat (by omega) (by omega)).mpr lt
    intro f
    cases f with
    | zero => simp [run]
    | succ =>
      rw [run, step, if_neg stop]
      first | rw [widen (w := 32) (by decide)] | rw [widen (w := 64) (by decide)]
      rw [if_pos safe, Int.toNat_natCast, if_pos test]
      simp only [Nat.succ_lt_succ_iff]
      exact exactFuel _
  · obtain ⟨v, hv, size, exactFuel⟩ := window xs key a b cut lo m
      left (by omega) (by omega) (fun i l h => part i l (by omega))
    refine ⟨v+1, by omega, by omega, ?_⟩
    have test := mt (part m.toNat (by omega) (by omega)).mp lt
    intro f
    cases f with
    | zero => simp [run]
    | succ =>
      rw [run, step, if_neg stop]
      first | rw [widen (w := 32) (by decide)] | rw [widen (w := 64) (by decide)]
      rw [if_pos safe, Int.toNat_natCast, if_neg test]
      simp only [Nat.succ_lt_succ_iff]
      exact exactFuel _
termination_by hi.toNat - lo.toNat
decreasing_by all_goals simp_wf; omega

theorem proved : Contract := by
  intro xs key lo hi cut left right bound part
  exact window xs key lo hi cut lo hi left right bound part
