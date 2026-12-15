import Contract

theorem proved : Contract := by
  intro a i v
  split
  next h =>
    refine ⟨a.setIfInBounds i.toNat v, by simp [implementation, h], ?_⟩
    intro j
    exact Vector.getElem_setIfInBounds j.isLt
  next h => simp [implementation, h]
