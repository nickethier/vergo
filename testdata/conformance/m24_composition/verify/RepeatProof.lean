import Contract

private theorem visits (n : BitVec 8) (x : BitVec 64) (fuel : Nat)
    (remaining : BitVec 8) (acc : BitVec 64) :
    run n x fuel remaining acc =
      if fuel ≤ remaining.toNat then .exhausted
      else .done (acc + BitVec.ofNat 64 remaining.toNat) := by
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
    simp only [run, step, Callee0.implementation, if_pos hz, ih, dec, update]
    split <;> split <;> first | rfl | omega

theorem proved : Contract := by
  intro n x fuel
  exact visits n x fuel n x
