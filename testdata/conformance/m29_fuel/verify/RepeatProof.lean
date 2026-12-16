import Contract

private theorem visits (n : BitVec 8) (x : BitVec 64) (fuel : Nat)
    (r : BitVec 8) (acc : BitVec 64) :
    run n x fuel r acc 0 0 false =
      if fuel ≤ 4 * r.toNat then .exhausted
      else .done (acc + BitVec.ofNat 64 (2 * r.toNat)) := by
  induction fuel using Nat.strongRecOn generalizing r acc with
  | ind f ih =>
    by_cases hz : r = 0
    · subst r
      cases f <;> simp [run, step]
    have pos : 0 < r.toNat := Nat.pos_of_ne_zero (fun h => hz (BitVec.eq_of_toNat_eq h))
    have dec : (r - 1).toNat = r.toNat - 1 :=
      BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ r from pos)
    have update : acc + 1 + 1 + BitVec.ofNat 64 (2 * (r.toNat - 1)) =
        acc + BitVec.ofNat 64 (2 * r.toNat) := by
      rw [BitVec.add_assoc acc 1 1, BitVec.add_assoc,
          show (1 : BitVec 64) + 1 = BitVec.ofNat 64 2 by rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    match f with
    | 0 => simp [run]
    | 1 | 2 | 3 =>
      simp only [run, step, if_pos hz, Bool.false_eq_true, if_false, if_true,
        if_pos (show (2 : BitVec 8) ≠ 0 by decide),
        if_pos (show (2 : BitVec 8) - 1 ≠ 0 by decide)]
      split <;> first | rfl | omega
    | k + 4 =>
      simp only [run, step, if_pos hz, Bool.false_eq_true,
        if_false, if_true, show (2 : BitVec 8) - 1 = 1 by decide,
        show (1 : BitVec 8) - 1 = 0 by decide, if_pos (show (2 : BitVec 8) ≠ 0 by decide),
        if_pos (show (1 : BitVec 8) ≠ 0 by decide), if_neg (show ¬((0 : BitVec 8) ≠ 0) by decide),
        ih k (by omega), dec, update]
      split <;> split <;> first | rfl | omega

theorem proved : Contract := by
  intro n x fuel
  exact visits n x fuel n x
