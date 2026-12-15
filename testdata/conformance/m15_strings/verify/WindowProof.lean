import Contract

theorem proved : Contract := by
  intro s i j
  unfold implementation
  split
  next h => rw [List.drop_take, show j.toNat - i.toNat = (j-i).toNat by omega]
  next _ => rfl
