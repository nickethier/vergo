import Contract

private theorem parity (x n : BitVec 8) (odd : Bool) (fuel : Nat) :
    run x fuel n odd =
      if fuel ≤ n.toNat then .exhausted
      else .done (decide (n.toNat % 2 = odd.toNat)) := by
  induction fuel generalizing n odd with
  | zero => simp [run]
  | succ f ih =>
    by_cases h : n = 0
    · subst n
      cases odd <;> simp [run, step]
    have pos : 0 < n.toNat := Nat.pos_of_ne_zero (fun e => h (BitVec.eq_of_toNat_eq e))
    have sub : (n-1).toNat = n.toNat - 1 := BitVec.toNat_sub_of_le (show (1 : BitVec 8) ≤ n from pos)
    cases odd <;> rw [run] <;> simp only [step, Bool.false_eq_true, if_false, if_true, if_neg h, ih, sub, Bool.toNat] <;>
      split <;> split <;> first | rfl | omega | simp; omega

theorem proved : Contract := by
  intro n fuel
  exact parity n n false fuel
