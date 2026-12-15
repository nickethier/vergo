import Contract

theorem proved : Contract := by
  intro grow x
  have h : (x.data ++ x.spare).take (x.data.length + x.spare.length) = x.data ++ x.spare := by
    rw [← List.length_append, List.take_length]
  simp [implementation, Storage.run, Storage.borrow, Storage.len, Storage.cap,
    Storage.window, h]
