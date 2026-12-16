import Contract

theorem proved : Contract := by
  intro xs x extra
  have h : implementation xs x 3 =
      .done (x + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 xs.length) := by
    simp [implementation, entry, run, step, Callee0.implementation]
  exact (implementation_stable xs x 3 extra (by rw [h]; simp)).trans h
