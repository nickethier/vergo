import Contract

theorem proved : Contract := by
  have step : stepCorrect := by
    intro a b x y k
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases eq : a = b <;> cases k <;>
      simp_all [implementation, increment, readCount] <;> split <;> simp_all
  refine ⟨step, ?_⟩
  intro ks
  induction ks with
  | nil => intro x; exact ⟨x, rfl, by simp⟩
  | cons h t ih =>
    intro x
    obtain ⟨z, hz, hc⟩ := ih (increment x h)
    refine ⟨z, ?_, ?_⟩
    · rw [runCounts, step 1 0 x x h]; simp [hz]
    · intro k
      rw [hc]
      cases k <;> cases h <;>
        simp [increment, readCount, BitVec.ofNat_add] <;> ac_rfl
