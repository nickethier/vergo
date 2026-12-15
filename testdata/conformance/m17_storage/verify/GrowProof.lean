import Contract

theorem proved : Contract := by
  intro grow x h
  have hx : x.data.length < storageLimit := by omega
  cases x with
  | mk xs tail i j =>
    cases xs <;> simp [implementation, Storage.borrow, Storage.len, Storage.cap,
      Storage.alloc, Storage.copyAt, Storage.extend] at *
    all_goals simp_all [Storage.run]
