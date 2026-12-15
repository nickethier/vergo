import Contract

theorem proved : Contract := by
  intro x extra
  have h : implementation x 8 = .done (x + 9) := by
    change Step.done (x + 3 + 3 + 3) = _
    simp [BitVec.add_assoc]
  exact (implementation_stable x 8 extra (by rw [h]; simp)).trans h
