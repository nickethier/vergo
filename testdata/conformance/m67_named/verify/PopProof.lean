import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  refine ⟨by decide, ?_⟩
  intro xs x bound
  have length : (((xs ++ [x]).length : Nat) : Int) - 1 = xs.length := by simp
  rw [implementation, length]
  first
    | rw [wrap64 (x := xs.length) (by omega) (by omega)]
    | rw [wrap32 (x := xs.length) (by omega) (by omega)]
  have before : ¬ (xs.length : Int) < 0 := by omega
  have inside : (xs.length : Int) < (xs.length : Int) + 1 := by omega
  have within : (xs.length : Int) ≤ (xs.length : Int) + 1 := by omega
  simp [before, inside, within]
