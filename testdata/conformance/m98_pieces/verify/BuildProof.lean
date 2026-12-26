import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (xs : List (List (BitVec 8))) (bound : xs.length < 2147483648) (fuel i : Nat)
    (out : List (BitVec 8)) (inside : i ≤ xs.length) (enough : xs.length - i < fuel) :
    run xs fuel out (i - 1) xs.length = .done (out ++ ((xs.drop i).map (· ++ [59])).flatten) := by
  induction fuel generalizing i out with
  | zero => omega
  | succ f ih =>
    have next (out) (more : i < xs.length) := ih (i + 1) out more (by omega)
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    rw [Int.toNat_natCast]
    by_cases more : i < xs.length
    · rw [List.drop_eq_getElem_cons more, List.map_cons, List.flatten_cons]
      have rest := next (out ++ (xs[i] ++ [59#8])) more
      simpa [more, -List.map_drop, List.append_assoc] using rest
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

theorem proved : Contract := by
  intro xs fuel enough bound
  simpa [implementation, entry] using visits xs bound fuel 0 [] (Nat.zero_le _) (by omega)
