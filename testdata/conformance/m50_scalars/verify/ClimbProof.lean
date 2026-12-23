import Contract

private theorem raise (l : BitVec 8) (h : l ≤ 10) :
    Callee0.implementation l 1 ≤ 10 ∧ (Callee0.implementation l 1).toNat = min 10 (l.toNat + 1) := by
  simp only [Callee0.implementation]
  repeat' split
  all_goals constructor <;> bv_omega

private theorem visits (l n : BitVec 8) (fuel : Nat) (s r : BitVec 8) (hs : s ≤ 10) (h : r.toNat < fuel) :
    ∃ out, run l n fuel s r = .done out ∧ out.toNat = min 10 (s.toNat + r.toNat) := by
  induction fuel generalizing s r with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    by_cases zero : r = 0
    · subst r
      exact ⟨s, by simp, by bv_omega⟩
    · obtain ⟨bound, next⟩ := raise s hs
      obtain ⟨out, eq, value⟩ := ih (Callee0.implementation s 1) (r - 1) bound (by bv_omega)
      refine ⟨out, by simp only [if_pos (show r ≠ 0 from zero), eq], ?_⟩
      rw [value, next]
      bv_omega

theorem proved : Contract := by
  intro l n fuel hl h
  exact visits l n fuel l n hl h
