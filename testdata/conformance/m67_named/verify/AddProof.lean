import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (xs : List (List (BitVec 8))) (tag : List (BitVec 8)) (bound : xs.length < 2147483648)
    (fuel i : Nat) (inside : i ≤ xs.length) (enough : xs.length - i < fuel) :
    Callee0.run xs tag fuel (i - 1) xs.length = .done (decide (tag ∈ xs.drop i)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee0.run, Callee0.step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < xs.length
    · have next := ih (i + 1) more (by omega)
      have split : tag ∈ xs.drop i ↔ tag = xs[i] ∨ tag ∈ xs.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons more, List.mem_cons]
      by_cases same : xs[i] = tag
      · simp [more, same, split]
      · have other : ¬ tag = xs[i] := fun h => same h.symm
        simpa [more, same, other, split] using next
    · simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]

private theorem has (xs : List (List (BitVec 8))) (tag : List (BitVec 8)) (fuel : Nat)
    (enough : xs.length < fuel) (bound : xs.length < 2147483648) :
    Callee0.implementation xs tag fuel = .done (decide (tag ∈ xs)) := by
  simpa [Callee0.implementation, Callee0.entry] using visits xs tag bound fuel 0 (Nat.zero_le _) (by omega)

theorem proved : Contract := by
  intro t tag fuel enough bound
  rw [implementation, has _ _ _ enough bound]
  by_cases there : tag ∈ t.f_Value <;> simp [ran0, Vergo.Run.bind, there]
