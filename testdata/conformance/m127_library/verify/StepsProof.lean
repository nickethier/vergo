import Contract

theorem proved : Contract := by
  intro xs
  have same : implementation xs = Vergo.compact xs := by simp [implementation, Callee0.implementation, Callee1.implementation]
  refine ⟨same ▸ Vergo.compact_sublist xs, fun x => same ▸ Vergo.compact_mem xs x, ?_, fun i h => ?_⟩
  · rw [same]; cases xs <;> rfl
  · simpa only [same] using Vergo.compact_next xs i (same ▸ h)
