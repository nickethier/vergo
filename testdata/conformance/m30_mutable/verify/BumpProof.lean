import Contract

private theorem visits (xs tail : List (BitVec 64)) (n : BitVec 8) (fuel : Nat)
    (remaining : BitVec 8) (acc : BitVec 64) :
    run xs n fuel remaining (acc :: tail) =
      if fuel ≤ remaining.toNat then .exhausted
      else .done ((acc + BitVec.ofNat 64 remaining.toNat) :: tail) := by
  induction fuel generalizing remaining acc with
  | zero => simp [run]
  | succ f ih =>
    by_cases hz : remaining = 0
    · subst remaining
      simp [run, step]
    have pos : 0 < remaining.toNat := by
      apply Nat.pos_of_ne_zero
      exact fun h => hz (BitVec.eq_of_toNat_eq h)
    have dec : (remaining - 1).toNat = remaining.toNat - 1 :=
      BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ remaining from pos)
    have update : acc + 1 + BitVec.ofNat 64 (remaining.toNat - 1) =
        acc + BitVec.ofNat 64 remaining.toNat := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    have gt : remaining > 0 := pos
    simp only [run, step, if_pos gt]
    have valid : 0 ≤ (0 : Nat) ∧ 0 < ((acc :: tail).length : Int) := by simp
    simp only [if_pos valid]
    change run xs n f (remaining-1) ((acc+1) :: tail) = _
    rw [ih, dec, update]
    split <;> split <;> first | rfl | omega

theorem proved : Contract := by
  intro xs n fuel
  cases xs with
  | nil =>
    cases fuel
    · rfl
    by_cases hz : n = 0
    · subst n
      rfl
    have gt : n > 0 := Nat.pos_of_ne_zero fun h => hz (BitVec.eq_of_toNat_eq h)
    simp only [implementation, entry, run, step, if_neg hz, if_pos gt]
    simp
  | cons a tail =>
    cases fuel
    · rfl
    exact visits (a :: tail) tail n _ n a
