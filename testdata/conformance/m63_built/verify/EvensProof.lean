import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem even (x : Int) : Int.tmod x 2 = 0 ↔ x % 2 = 0 :=
  Int.dvd_iff_tmod_eq_zero.symm.trans Int.dvd_iff_emod_eq_zero

private theorem small (x : Int) : -2 < Int.tmod x 2 ∧ Int.tmod x 2 < 2 := by
  have := Int.tmod_lt_of_pos x (show (0 : Int) < 2 by decide)
  have := Int.lt_tmod_of_pos x (show (0 : Int) < 2 by decide)
  omega

private theorem visits (xs : List Int) (bound : xs.length < 2147483648) (fuel i : Nat) (out : List Int)
    (inside : i ≤ xs.length) (enough : xs.length - i < fuel) :
    run xs fuel out (i - 1) xs.length = .done (out ++ (xs.drop i).filter (fun x => x % 2 = 0)) := by
  induction fuel generalizing i out with
  | zero => omega
  | succ f ih =>
    have next (out) (more : i < xs.length) := ih (i + 1) out more (by omega)
    have range := small (xs[i]?.getD 0)
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    rw [Int.toNat_natCast]
    first
      | rw [wrap64 (x := Int.tmod _ 2) (by omega) (by omega)]
      | rw [wrap32 (x := Int.tmod _ 2) (by omega) (by omega)]
    by_cases more : i < xs.length
    · rw [List.drop_eq_getElem_cons more, List.filter_cons]
      have here : xs[i]?.getD 0 = xs[i] := by simp [more]
      have := even xs[i]
      by_cases keep : xs[i] % 2 = 0
      · simpa [more, keep, this, here] using next (out ++ [xs[i]]) more
      · simpa [more, keep, this, here] using next out more
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

theorem proved : Contract := by
  intro xs fuel enough bound
  simpa [implementation, entry] using visits xs bound fuel 0 [] (Nat.zero_le _) (by omega)
