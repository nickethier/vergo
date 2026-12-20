import Contract

private theorem first (xs : List (BitVec 8)) (t : BitVec 8)
    (bound : (xs.length : Int) < indexLimit) (rest pre : List (BitVec 8)) (h : xs = pre ++ rest) :
    searchRun xs t (rest.length + 1) (pre.length - 1) xs.length =
      if rest.findIdx (matchesByte t) = rest.length then .done (-1)
      else .done (pre.length + (rest.findIdx (matchesByte t) : Int)) := by
  induction rest generalizing pre
  all_goals
    have hi : pre.length ≤ xs.length := by rw [h]; simp
    unfold indexLimit at bound
    unfold searchRun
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
    simp [searchRun] at next
    by_cases yes : matchesByte t x = true
    · simp [matchesByte, -BitVec.not_lt] at yes
      simp [lt, List.findIdx_cons, matchesByte, Callee0.implementation, yes]
    · simp [matchesByte, -BitVec.not_lt] at yes
      simp [lt, List.findIdx_cons, matchesByte, Callee0.implementation, yes, next, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem proved : Contract := by
  intro xs t bound
  simpa [implementation, entry, searchRun] using first xs t bound xs [] (by simp)
