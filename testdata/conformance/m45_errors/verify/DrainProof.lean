import Contract

private theorem visits (n stop : BitVec 8) (fuel : Nat) (r : BitVec 8) (h : r.toNat < fuel) :
    run n stop fuel r =
      if stop ≠ 0 ∧ stop ≤ r then .done stop true else .done 0 false := by
  induction fuel generalizing r with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    by_cases zero : r = 0
    · subst r
      simp
    · by_cases hit : r = stop
      · subst stop
        have nonzero : ¬ r = 0#8 := zero
        simp [nonzero]
      · have pos : r.toNat ≠ 0 := fun e => zero (BitVec.eq_of_toNat_eq e)
        have dec : (r - 1).toNat = r.toNat - 1 :=
          BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ r by rw [BitVec.le_def]; change 1 ≤ _; omega)
        have other : r.toNat ≠ stop.toNat := fun e => hit (BitVec.eq_of_toNat_eq e)
        have same : (stop ≠ 0 ∧ stop ≤ r - 1) ↔ (stop ≠ 0 ∧ stop ≤ r) :=
          and_congr_right fun _ => by
            simp only [BitVec.le_def, dec]
            omega
        simp only [if_pos (show r ≠ 0 from zero), if_neg hit, ih (r - 1) (by omega), same]

theorem proved : Contract := by
  intro n stop fuel h
  exact visits n stop fuel n h
