import Contract

private theorem visits (xs : List (BitVec 64))
    (bound : (xs.length : Int) < indexLimit) (rest pre : List (BitVec 64)) (h : xs = pre ++ rest) :
    run xs (rest.length + 1) (pre.length - 1) xs.length = .done (decide (0 ∈ rest)) := by
  induction rest generalizing pre
  all_goals
    have hi : pre.length ≤ xs.length := by rw [h]; simp
    unfold indexLimit at bound
    rw [run, step]
    simp only [Int.add_comm (1 : Int), Int.sub_add_cancel]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  case nil => simp [h]
  case cons x rest ih =>
    have lt : pre.length < xs.length := by rw [h]; simp
    have get : xs[pre.length]? = some x := by
      rw [h, List.getElem?_append_right (by omega)]
      simp
    simp only [Int.toNat_natCast, get, Option.getD_some]
    have next := ih (pre ++ [x]) (by simpa using h)
    simp at next
    by_cases zero : x = 0
    · simp [lt, zero]
    · have nonzero : ¬ x = 0#64 := zero
      have other : ¬ 0#64 = x := fun e => zero e.symm
      simp [lt, nonzero, next, other]

theorem proved : Contract := by
  intro xs bound
  simpa [implementation, entry] using visits xs bound xs [] (by simp)
