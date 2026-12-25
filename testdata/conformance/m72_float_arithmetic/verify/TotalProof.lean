import Contract

private theorem next {w : Nat} (n : Nat) (h : n < 2 ^ 31) (hw : w = 32 ∨ w = 64) :
    (BitVec.ofInt w (1 + ((n : Int) - 1))).toInt = n := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  rcases hw with rfl | rfl <;> omega

-- sum holds the first n elements.
private theorem visits (xs : List (BitVec 64)) (small : xs.length < 2 ^ 31) (fuel n : Nat) (sum : BitVec 64)
    (hn : n ≤ xs.length) (enough : xs.length - n < fuel) :
    run xs fuel sum ((n : Int) - 1) xs.length = .done ((xs.drop n).foldl Vergo.Float64.add sum) := by
  induction fuel generalizing n sum with
  | zero => omega
  | succ f ih =>
    rw [run, step, next n (by omega)]
    rotate_left
    · simp
    by_cases more : n < xs.length
    · have get : (xs[(n : Int).toNat]?).getD 0 = xs[n] := by simp [more]
      have back : (n : Int) = ((n + 1 : Nat) : Int) - 1 := by omega
      rw [if_pos (by omega), if_pos (by omega), get, List.drop_eq_getElem_cons more, List.foldl_cons]
      simp only []
      rw [back]
      exact ih (n + 1) _ (by omega) (by omega)
    · rw [if_neg (by omega), List.drop_eq_nil_of_le (by omega)]
      rfl

theorem proved : Contract := fun xs fuel small enough =>
  visits xs small fuel 0 0 (by omega) (by omega)
