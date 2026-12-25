import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (tags : List GoRecords.Tag) (order : Int) (bound : tags.length < 2147483648)
    (fuel i : Nat) (inside : i ≤ tags.length) (enough : tags.length - i < fuel) :
    ∃ r, run tags order fuel (i - 1) tags.length = .done r ∧
      match (tags.drop i).find? (fun t => t.f_Order = order) with
      | some t => r = ⟨true, t⟩
      | none => r.f_NonNil = false := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < tags.length
    · rw [List.drop_eq_getElem_cons more, List.find?_cons]
      by_cases same : tags[i].f_Order = order
      · simp [more, same]
      · simpa [more, same] using ih (i + 1) more (by omega)
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

theorem proved : Contract := by
  intro tags order fuel enough bound
  simpa [implementation, entry] using visits tags order bound fuel 0 (Nat.zero_le _) (by omega)
