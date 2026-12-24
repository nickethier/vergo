import Contract

-- One lemma for each row that the search visits.
private theorem row0 (w : Int) : Callee0.Callee0.step w (-1) =
    if w < 2 then .done 0 false else if w ≤ 5 then .done 4 true else .next 0 := by
  simp [Callee0.Callee0.step]
private theorem row1 (w : Int) : Callee0.Callee0.step w 0 =
    if w < 6 then .done 0 false else if w ≤ 10 then .done 7 true else .next 1 := by
  simp [Callee0.Callee0.step]
private theorem row2 (w : Int) : Callee0.Callee0.step w 1 =
    if w < 20 then .done 0 false else if w ≤ 30 then .done 15 true else .next 2 := by
  simp [Callee0.Callee0.step]
private theorem last (w : Int) : Callee0.Callee0.step w 2 = .done 0 false := by
  simp [Callee0.Callee0.step]

private def charge (w : Int) : Callee0.Callee0.Step :=
  if 2 ≤ w ∧ w ≤ 5 then .done 4 true
  else if 6 ≤ w ∧ w ≤ 10 then .done 7 true
  else if 20 ≤ w ∧ w ≤ 30 then .done 15 true
  else .done 0 false

private theorem search (w : Int) (k : Nat) : Callee0.Callee0.implementation w (k + 4) = charge w := by
  simp only [Callee0.Callee0.implementation, Callee0.Callee0.entry, Callee0.Callee0.run, row0]
  by_cases a : w < 2
  · rw [if_pos a, charge, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases b : w ≤ 5
  · rw [if_neg a, if_pos b, charge, if_pos (by omega)]
  simp only [a, b, if_false, row1]
  by_cases a : w < 6
  · omega
  by_cases b : w ≤ 10
  · rw [if_neg a, if_pos b, charge, if_neg (by omega), if_pos (by omega)]
  simp only [a, b, if_false, row2]
  by_cases a : w < 20
  · rw [if_pos a, charge, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases b : w ≤ 30
  · rw [if_neg a, if_pos b, charge, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [a, b, if_false, last]
  rw [charge, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem proved : Contract := by
  intro weight fuel enough
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 4 := ⟨fuel - 4, by omega⟩
  rw [implementation, Callee0.implementation, search, charge]
  repeat' split
  all_goals rfl
