import Contract

theorem proved : Contract := by
  intro b i
  unfold implementation
  split
  next h => simp [h.1, show i.toNat < b.length by omega]
  next h => rw [dif_neg (by omega)]
