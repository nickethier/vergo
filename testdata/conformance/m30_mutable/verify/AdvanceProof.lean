import Contract
open GoRecords

private theorem visits (a b) (x y : Cell) (n k : BitVec 8) (m : Cell)
    (fuel : Nat) (ha : a ≠ 0) :
    run a b x y n fuel k m (if a = b then m else y) =
    advanceSpec false (decide (b = 0)) (decide (a = b)) fuel k.toNat m (if a = b then m else y) := by
  induction fuel generalizing k m with
  | zero => rfl
  | succ f ih =>
    by_cases hz : k = 0
    · subst k
      by_cases hb : b = 0
      · subst b
        simp only [run, step, if_neg ha]
        simp [advanceSpec]
      by_cases he : a = b <;> simp only [run, step, if_neg ha, if_neg hb, he, ↓reduceIte] <;> simp [advanceSpec]
    have pos : 0 < k.toNat := Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq h)
    have gt : k > 0 := pos
    by_cases ho : k = 1
    · subst k
      by_cases hb : b = 0
      · subst b
        simp only [run, step, if_neg ha]
        simp [advanceSpec]
      by_cases he : a = b <;> simp only [run, step, if_neg ha, if_neg hb, he, ↓reduceIte] <;> simp [advanceSpec, bump] <;> exact hb
    have dec : (k - 1).toNat = k.toNat - 1 :=
      BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ k from pos)
    have big : k.toNat ≠ 1 := fun h => ho (BitVec.eq_of_toNat_eq h)
    obtain ⟨i, h⟩ : ∃ i, k.toNat = i + 2 := ⟨k.toNat - 2, by omega⟩
    specialize ih (k-1) (bump m)
    rw [show (k-1).toNat = i+1 by omega] at ih
    rw [h, advanceSpec]
    by_cases hb : b = 0
    · subst b
      simp only [run, step, if_neg ha, if_pos gt, if_neg ho, ↓reduceIte, bump] at ih ⊢
      simp_all
    by_cases he : a = b <;>
      simp only [run, step, if_neg ha, if_neg hb, he, if_pos gt, if_neg ho, ↓reduceIte, bump] at ih ⊢ <;>
      simp_all

theorem proved : Contract := by
  intro a b x y n fuel
  by_cases ha : a = 0
  · subst a
    cases fuel with
    | zero => simp [implementation, entry, run, advanceSpec]
    | succ f =>
      by_cases hz : n = 0
      · subst n
        simp [implementation, entry, run, step, advanceSpec]
      have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq h)
      have gt : n > 0 := pos
      by_cases ho : n = 1
      · subst n
        by_cases hb : b = 0 <;> simp_all [implementation, entry, run, step, advanceSpec, bump]
      have big : n.toNat ≠ 1 := fun h => ho (BitVec.eq_of_toNat_eq h)
      obtain ⟨i, h⟩ : ∃ i, n.toNat = i + 2 := ⟨n.toNat - 2, by omega⟩
      rw [h, advanceSpec]
      by_cases hb : b = 0 <;> simp_all [implementation, entry, run, step]
  have h := visits a b x y n n x fuel ha
  by_cases hb : b = 0
  · subst b
    simp_all [implementation, entry]
  by_cases he : a = b <;> simp_all [implementation, entry]
