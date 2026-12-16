import Contract

theorem proved : Contract := by
  intro grow x h
  have h4 : 4 < storageLimit := by decide
  simp [implementation, Storage.run, Storage.borrow, Storage.len, Storage.cap,
    Storage.alloc, Storage.copyAt, Storage.window, Storage.refresh, Storage.observe, Storage.extend, h, h4]
  cases x.data with
  | nil => simp
  | cons a xs => cases xs <;> simp
