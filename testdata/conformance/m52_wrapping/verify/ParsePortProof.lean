import Contract

theorem proved : Contract := by
  intro p
  by_cases low : p < 1
  · exact ⟨0, true, by simp [implementation, Callee0.implementation, low], by simp; omega, by simp, by simp⟩
  · by_cases high : p > 65535
    · exact ⟨0, true, by simp [implementation, Callee0.implementation, low, high], by simp; omega, by simp, by simp⟩
    · refine ⟨BitVec.ofInt 16 p, false, by simp [implementation, Callee0.implementation, low, high], by simp; omega, ?_, by simp⟩
      intro _
      rw [BitVec.toNat_ofInt]
      omega
