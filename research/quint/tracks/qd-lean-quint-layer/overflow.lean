
-- Appended to `vergo emit -profile move -func MoveWrap`.
theorem overflow_refuted : Agreement ∧
    implementation ⟨1, 18446744073709551615⟩ 1 = (⟨0, 0⟩, true) ∧
    ¬ Contract.Contract := by
  refine ⟨validated, by decide, ?_⟩
  intro spec
  have mismatch : implementation ⟨1, 18446744073709551615⟩ 1 ≠
      (⟨1, 18446744073709551615⟩, false) := by decide
  exact mismatch (spec ⟨1, 18446744073709551615⟩ 1 (by decide) (by decide) (by decide)).1
#print axioms overflow_refuted
