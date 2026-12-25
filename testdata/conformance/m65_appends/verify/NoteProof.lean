import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (c : GoRecords.Cart) (notes : List (List (BitVec 8))) (bound : notes.length < 2147483648)
    (fuel i : Nat) (now : GoRecords.Cart) (inside : i ≤ notes.length) (enough : notes.length - i < fuel) :
    run c notes fuel (i - 1) notes.length now = .done { now with f_Notes := now.f_Notes ++ notes.drop i } := by
  induction fuel generalizing i now with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < notes.length
    · have next := ih (i + 1) { now with f_Notes := now.f_Notes ++ [notes[i]] } more (by omega)
      rw [List.drop_eq_getElem_cons more]
      simpa [more] using next
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

theorem proved : Contract := by
  intro c notes fuel enough bound
  simpa [implementation, entry] using visits c notes bound fuel 0 c (Nat.zero_le _) (by omega)
