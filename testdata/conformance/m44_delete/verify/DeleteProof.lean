import Contract

theorem proved : Contract := by
  intro grow x low high hx
  simp [implementation, Storage.borrow, Storage.len, Storage.cap, Storage.alloc,
    Storage.copyAt, Storage.eq, hx]
  split
  · rename_i bounds
    split
    · rename_i eq
      simp [Storage.run, eq]
    · have lo : low.data.length ≤ x.data.length := by omega
      have reuse : x.data.length - high.data.length ≤ x.data.length - low.data.length := by omega
      have short : low.data.length + (x.data.length - high.data.length) ≤ x.data.length := by omega
      simp [Storage.window, Storage.extend, Storage.clearSpare, Storage.len, lo, bounds.2,
        Nat.min_eq_left lo, reuse, short, Nat.lt_of_le_of_lt short hx, Storage.run]
      have cap : low.data.length + (x.data.length - high.data.length +
          (x.data.length - (low.data.length + (x.data.length - high.data.length)))) = x.data.length := by omega
      rw [cap, Nat.min_self, Nat.add_sub_of_le short, List.drop_length, List.append_nil]
      congr 1 <;> omega
  · simp [Storage.run]
