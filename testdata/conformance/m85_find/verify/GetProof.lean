import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (s : GoRecords.ShelfPointer) (id : Int)
    (bound : s.f_Value.f_items.length < 2147483648) (set : ∀ p ∈ s.f_Value.f_items, p.f_NonNil = true)
    (fuel i : Nat) (inside : i ≤ s.f_Value.f_items.length) (enough : s.f_Value.f_items.length - i < fuel) :
    ∃ r, match (s.f_Value.f_items.drop i).find? (fun p => p.f_Value.f_ID = id) with
      | some p => run s id fuel (i - 1) s.f_Value.f_items.length = .done r false ∧ r = p
      | none => run s id fuel (i - 1) s.f_Value.f_items.length = .done r true ∧ r.f_NonNil = false := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < s.f_Value.f_items.length
    · rw [List.drop_eq_getElem_cons more, List.find?_cons]
      have item := set s.f_Value.f_items[i] (List.getElem_mem more)
      by_cases same : s.f_Value.f_items[i].f_Value.f_ID = id
      · simp [more, item, same]
      · simpa [more, item, same] using ih (i + 1) more (by omega)
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

theorem proved : Contract := by
  intro s id fuel nonnil enough bound set
  simpa [implementation, entry, nonnil] using visits s id bound set fuel 0 (Nat.zero_le _) (by omega)
