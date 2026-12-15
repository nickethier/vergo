import Contract

theorem proved : Contract := by
  intro x extra
  refine ⟨rfl, ?_⟩
  have h : implementation x 3 = .done (x + 7) := by
    change Step.done (x + 4 + 3) = _
    rw [BitVec.add_assoc]
    rfl
  exact (implementation_stable x 3 extra (by rw [h]; simp)).trans h
