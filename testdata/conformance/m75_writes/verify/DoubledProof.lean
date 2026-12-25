import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

-- After i visits, the first i elements are written and the rest are zero.
private def filled (xs : List Int) (i : Nat) : List Int :=
  (xs.take i).map (2 * ·) ++ List.replicate (xs.length - i) 0

private theorem filled_length (xs : List Int) (i : Nat) (inside : i ≤ xs.length) :
    (filled xs i).length = xs.length := by
  simp [filled]; omega

private theorem filled_next (xs : List Int) (i : Nat) (more : i < xs.length) :
    (filled xs i).set i (2 * xs[i]) = filled xs (i + 1) := by
  rw [filled, List.set_append_right _ _ (by simp; omega), filled, List.take_succ_eq_append_getElem more,
    show xs.length - i = (xs.length - (i + 1)) + 1 by omega, List.replicate_succ]
  simp [Nat.min_eq_left (Nat.le_of_lt more), -List.map_take, -List.take_append_getElem]

private theorem visits (xs : List Int) (bound : xs.length < 2147483648)
    (small : ∀ x ∈ xs, -1073741824 ≤ x ∧ x < 1073741824) (fuel i : Nat)
    (inside : i ≤ xs.length) (enough : xs.length - i < fuel) :
    run xs fuel (i - 1) (filled xs i) xs.length = .done (xs.map (2 * ·)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    have size := filled_length xs i inside
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < xs.length
    · have here : xs[i]?.getD 0 = xs[i] := by simp [more]
      have := small xs[i] (List.getElem_mem more)
      rw [Int.toNat_natCast, here]
      first
        | rw [wrap64 (x := 2 * xs[i]) (by omega) (by omega)]
        | rw [wrap32 (x := 2 * xs[i]) (by omega) (by omega)]
      have next := ih (i + 1) more (by omega)
      rw [← filled_next xs i more] at next
      simpa [more, size] using next
    · have full : i = xs.length := by omega
      subst full
      simp [filled]

theorem proved : Contract := by
  intro xs fuel enough bound small
  have := visits xs bound small fuel 0 (Nat.zero_le _) (by omega)
  simpa [implementation, entry, filled] using this
