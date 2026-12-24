import Contract

private theorem ends (n d : BitVec 16) (large : 1 < d) (fuel : Nat) (s : BitVec 16) (c : Int)
    (h : s.toNat < fuel) : ∃ count, run n d fuel s c = .done count := by
  have two : 2 ≤ d.toNat := by simpa [BitVec.lt_def] using large
  have some : d ≠ 0 := by intro zero; subst zero; simp at two
  induction fuel generalizing s c with
  | zero => omega
  | succ f ih =>
    by_cases zero : s = 0
    · exact ⟨c, by simp [run, step, zero]⟩
    · have positive : 0 < s.toNat := by
        have : s.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have smaller : (s / d).toNat < s.toNat := by
        rw [BitVec.toNat_udiv]
        exact Nat.div_lt_self positive two
      obtain ⟨count, result⟩ := ih (s / d) _ (by omega)
      refine ⟨count, ?_⟩
      rw [run, step, if_pos zero, Callee0.implementation, if_pos some]
      exact result

theorem proved : Contract := by
  refine ⟨fun n fuel some => ?_, fun n d fuel large h => ends n d large fuel n 0 h⟩
  simp only [implementation, entry, run, step, if_pos some]
  rfl
