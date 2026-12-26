import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x < 2147483648) :
    (BitVec.ofInt 64 x).toInt = x ∧ (BitVec.ofInt 32 x).toInt = x := by
  simp only [BitVec.toInt_ofInt]
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro c k low high
  constructor
  · intro ⟨a, b⟩
    have h1 : ¬ k < 0 := by omega
    have h2 : ¬ k > c.f_n := by omega
    simp only [implementation, h1, h2, if_false, wrap (x := c.f_n - k) (by omega) (by omega)]
  · intro h
    by_cases a : k < 0
    · simp only [implementation, a, if_true]
    · have b : k > c.f_n := by omega
      simp only [implementation, a, b, if_true, if_false]
