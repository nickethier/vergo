import Contract

theorem proved : Contract := by
  intro grow x h
  have ha : x.data.take (x.data.length + 1) = x.data := List.take_of_length_le (by omega)
  have hb : (x.data ++ [0]).take (x.data.length + 1) = x.data ++ [0] := List.take_of_length_le (by simp)
  have hc : (x.data ++ [0]).take 1 = [x.data.headD 0] := by cases x.data <;> simp
  simp [implementation, Storage.run, Storage.borrow, Storage.len, Storage.cap,
    Storage.alloc, Storage.copyAt, Storage.window, Storage.refresh, Storage.copied, Nat.add_eq, h, ha, hb, hc, Nat.add_comm 1]
