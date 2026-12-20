import Contract

theorem proved : Contract := by
  intro xs key fuel size
  suffices ∀ (i : Nat) (a : BitVec 16), i ≤ xs.length →
      run xs key fuel (i - 1 : Int) a xs.length =
        if fuel ≤ xs.length - i then .exhausted
        else .done (a + BitVec.ofNat 16 ((xs.drop i).count key)) by
    simpa [implementation, entry] using this 0 0 (by omega)
  induction fuel with
  | zero => simp [run]
  | succ f ih =>
    intro i a bound
    rw [run, step]
    simp only [Int.add_comm (1 : Int), Int.sub_add_cancel]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    by_cases more : i < xs.length
    · have lt : (i : Int) < xs.length := by omega
      rw [if_pos lt, if_pos ⟨by omega, lt⟩, Int.toNat_natCast, List.getElem?_eq_getElem more,
          Option.getD_some, List.drop_eq_getElem_cons more, List.count_cons]
      have fuelStep : f+1 ≤ xs.length-i ↔ f ≤ xs.length-(i+1) := by omega
      by_cases hit : xs[i] = key
      · simp only [hit, if_true, beq_self_eq_true, fuelStep]
        rw [show (i : Int) = (↑(i+1 : Nat) - 1 : Int) by omega, ih _ _ more]
        rw [Nat.add_comm ((xs.drop (i+1)).count key) 1, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      · simp only [hit, if_false, beq_eq_false_iff_ne.mpr hit, Bool.false_eq_true,
          Nat.add_zero, fuelStep]
        rw [show (i : Int) = (↑(i+1 : Nat) - 1 : Int) by omega, ih _ _ more]
    · have done : i = xs.length := by omega
      simp [done]
