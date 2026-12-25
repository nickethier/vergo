import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (xs : List (List (BitVec 8))) (tag : List (BitVec 8)) (bound : xs.length < 2147483648)
    (fuel i : Nat) (inside : i ≤ xs.length) (enough : xs.length - i < fuel) :
    Callee0.Callee0.run xs tag fuel (i - 1) xs.length = .done (decide (tag ∈ xs.drop i)) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee0.Callee0.run, Callee0.Callee0.step]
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
    Callee0.Callee0.implementation xs tag fuel = .done (decide (tag ∈ xs)) := by
  simpa [Callee0.Callee0.implementation, Callee0.Callee0.entry] using visits xs tag bound fuel 0 (Nat.zero_le _) (by omega)

private theorem add (t : GoRecords.Tags) (tag : List (BitVec 8)) (fuel : Nat)
    (enough : t.f_Value.length < fuel) (bound : t.f_Value.length < 2147483648) :
    Callee0.implementation t tag fuel = .done (if tag ∈ t.f_Value then t else ⟨t.f_Value ++ [tag]⟩) := by
  rw [Callee0.implementation, has _ _ _ enough bound]
  by_cases there : tag ∈ t.f_Value <;> simp [Callee0.ran0, Vergo.Run.bind, there]

theorem proved : Contract := by
  intro tag fuel enough
  have first := add ⟨[]⟩ tag fuel (by simp; omega) (by simp)
  have second := add ⟨[tag]⟩ tag fuel (by simpa using enough) (by simp)
  simp only [List.not_mem_nil, if_false, List.nil_append] at first
  simp only [List.mem_singleton, if_true] at second
  rw [implementation, first]
  simp only [ran0, Vergo.Run.bind]
  rw [second]
  simp [Callee1.implementation]
