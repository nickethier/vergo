import Contract

private def good (s : List (BitVec 8)) : Bool :=
  s.head? == some 47 && !has s [47, 47] && !has (s ++ [47]) [47, 46, 47] && !has (s ++ [47]) [47, 46, 46, 47]

private theorem all : ∀ p ∈ texts 4, (match implementation p 40 with | .done s => good s | _ => false) = true := by
  decide +kernel

theorem proved : Contract := by
  intro p hp
  have h := all p hp
  cases e : implementation p 40 with
  | done s =>
    rw [e] at h
    simp only [good, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨40, s, e, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | _ => rw [e] at h; simp at h
