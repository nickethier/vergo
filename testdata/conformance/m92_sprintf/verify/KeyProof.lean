import Contract

private theorem split (a c b d : List (BitVec 8)) (first : 58 ∉ a) (second : 58 ∉ c)
    (same : a ++ 58 :: b = c ++ 58 :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa using same
    | cons x c => simp at same second; exact absurd same.1 second.1
  | cons x a ih =>
    cases c with
    | nil => simp at same first; exact absurd same.1.symm first.1
    | cons y c =>
      simp at same first second
      have rest := ih c first.2 second.2 same.2
      exact ⟨by rw [same.1, rest.1], rest.2⟩

private theorem text (tenant name : List (BitVec 8)) : implementation tenant name = tenant ++ 58 :: name := by
  simp [implementation]

theorem proved : Contract := by
  refine ⟨text, fun a b c d first second same => ?_⟩
  rw [text, text] at same
  exact split a c b d first second same
