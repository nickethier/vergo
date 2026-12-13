import Contract

theorem proved : Contract := by
  intro xs i
  unfold implementation
  split
  · next h => simp [show ¬ i < 0 by omega, show i.toNat < xs.length by omega]
  · split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]
