import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x ≤ 2147483647) :
    x.bmod 18446744073709551616 = x ∧ x.bmod 4294967296 = x := by
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro xs i bound low
  simp [implementation]
  by_cases inside : 0 ≤ i ∧ i < xs.length
  · simp [inside, wrap (x := 1 + i) (by omega) (by omega), show i ≤ xs.length by omega,
      show 0 ≤ 1 + i by omega, show 1 + i ≤ xs.length by omega, List.eraseIdx_eq_take_drop_succ,
      show (1 + i).toNat = i.toNat + 1 by omega]
  · simp only [inside, if_false]
    split
    · next h =>
      have : i = xs.length := by omega
      subst this
      split
      · next g =>
        exfalso
        by_cases top : xs.length = 2147483647
        · simp [top] at g
        · simp only [wrap (x := 1 + xs.length) (by omega) (by omega)] at g
          omega
      · rfl
    · rfl
