import Contract

private def good (b : BitVec 8) (r : List (BitVec 8)) : Bool :=
  r == [47] ++ r.drop 1 && decide (r.drop 1 ≠ [] ∧ (∀ c ∈ r.drop 1, c ∉ ([32, 47, 63, 35] : List (BitVec 8))) ∧ (43 ∈ r.drop 1 ↔ b = 43))

private theorem all : ∀ b ∈ bytes, (match implementation [b] 20 with | .done r => good b r | _ => false) = true := by
  decide +kernel

theorem proved : Contract := by
  intro b hb
  have h := all b hb
  cases e : implementation [b] 20 with
  | done r =>
    rw [e] at h
    simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨20, r.drop 1, by rw [← h.1]; exact e, h.2⟩
  | _ => rw [e] at h; simp at h
