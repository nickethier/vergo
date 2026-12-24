import Contract

theorem opened (balance : Int) :
    Callee0.implementation balance =
      if 0 ≤ balance ∧ balance ≤ 1000 then (⟨balance, [111, 112, 101, 110]⟩, false)
      else (⟨0, []⟩, true) := by
  simp only [Callee0.implementation, Callee0.Callee0.implementation]
  grind

theorem proved : Contract := by
  intro source target n
  have word (x : Int) (a : 0 ≤ x) (b : x ≤ 2000) : (BitVec.ofInt 64 x).toInt = x := by
    simp only [BitVec.toInt_ofInt, Int.bmod]
    omega
  simp only [implementation, opened, Callee1.implementation]
  by_cases p : 0 ≤ source ∧ source ≤ 1000
  · by_cases q : 0 ≤ target ∧ target ≤ 1000
    · by_cases r : 0 < n ∧ n ≤ source
      · have left := word (source - n) (by omega) (by omega)
        have right := word (target + n) (by omega) (by omega)
        simp [p, q, r, left, right, show ¬ n ≤ 0 by omega, show ¬ source < n by omega,
          -BitVec.toInt_ofInt]
      · by_cases s : n ≤ 0
        · simp [p, q, s, show ¬ 0 < n by omega]
        · simp [p, q, s, show source < n by omega, show ¬ n ≤ source by omega]
    · simp [p, q]
  · simp [p]
