import Contract

open GoRecords

private theorem visits (a b) (x y : BoolCounts) (n k : BitVec 8) (m : BoolCounts)
    (fuel : Nat) (ha : a ≠ 0) :
    run a b x y n fuel k m (if a = b then m else y) =
      if fuel ≤ k.toNat then .exhausted
      else .done (count k.toNat m) (if a = b then count k.toNat m else y) := by
  induction fuel generalizing k m with
  | zero => simp [run]
  | succ f ih =>
    by_cases hz : k = 0
    · subst k
      by_cases hb : b = 0
      · subst b
        simp only [run, step, if_neg ha]; simp [count]
      by_cases he : a = b <;> simp only [run, step, if_neg ha, if_neg hb, he, ↓reduceIte] <;> simp [count]
    have pos : 0 < k.toNat := Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq h)
    have gt : k > 0 := pos
    have dec : (k - 1).toNat = k.toNat - 1 :=
      BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ k from pos)
    have recStep : count k.toNat m = count (k - 1).toNat (increment m) := by
      rw [dec]
      conv => lhs; rw [← Nat.succ_pred_eq_of_pos pos, count]
      rfl
    have hf : f+1 ≤ k.toNat ↔ f ≤ (k-1).toNat := by omega
    simp only [run, recStep, hf]
    specialize ih (k-1) (increment m)
    rw [← ih]
    by_cases hb : b = 0
    · subst b
      cases hm : m.f_HasTrue <;> simp only [step, if_neg ha, if_pos gt, hm, increment] <;> simp
    by_cases he : a = b <;> cases hm : m.f_HasTrue <;>
      simp only [step, if_neg ha, if_neg hb, he, if_pos gt, increment, hm] <;> simp

theorem proved : Contract := by
  intro a b x y n fuel
  by_cases ha : a = 0
  · subst a
    cases fuel with
    | zero => simp [implementation, entry, run]
    | succ f =>
      by_cases hz : n = 0
      · subst n
        simp [implementation, entry, run, step, count]
      have gt : n > 0 := Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq h)
      by_cases hb : b = 0 <;> simp only [implementation, entry, run, step, hb] <;> simp_all
  have h := visits a b x y n n x fuel ha
  by_cases hb : b = 0
  · subst b
    cases fuel <;> simp_all [implementation, entry, run]
  by_cases he : a = b <;> cases fuel <;> simp_all [implementation, entry, run]
