import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem visits (items : List GoRecords.Item) (min : Int) (bound : items.length < 2147483648)
    (fuel i : Nat) (kept : List GoRecords.Item) (dropped : Nat)
    (inside : i ≤ items.length) (count : dropped ≤ i) (enough : items.length - i < fuel) :
    ∃ total : Int, run items min fuel kept dropped (i - 1) items.length =
        .done (kept ++ (items.drop i).filter (fun it => min ≤ it.f_N)) total ∧
      ((items.drop i).filter (fun it => min ≤ it.f_N)).length + total = items.length - i + dropped := by
  induction fuel generalizing i kept dropped with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    rw [show (1 : Int) + (i - 1) = i by omega]
    first
      | rw [wrap64 (x := i) (by omega) (by omega)]
      | rw [wrap32 (x := i) (by omega) (by omega)]
    by_cases more : i < items.length
    · first
        | rw [wrap64 (x := 1 + dropped) (by omega) (by omega)]
        | rw [wrap32 (x := 1 + dropped) (by omega) (by omega)]
      rw [List.drop_eq_getElem_cons more, List.filter_cons]
      by_cases keep : min ≤ items[i].f_N
      · obtain ⟨total, result, sum⟩ := ih (i + 1) (kept ++ [items[i]]) dropped more (by omega) (by omega)
        refine ⟨total, ?_, ?_⟩
        · simpa [more, keep, show ¬ items[i].f_N < min by omega] using result
        · simp [keep] at sum ⊢
          omega
      · obtain ⟨total, result, sum⟩ := ih (i + 1) kept (dropped + 1) more (by omega) (by omega)
        refine ⟨total, ?_, ?_⟩
        · simpa [more, keep, show items[i].f_N < min by omega, Int.add_comm] using result
        · simp [keep] at sum ⊢
          omega
    · refine ⟨dropped, ?_, ?_⟩ <;> simp [more, List.drop_eq_nil_of_le (Nat.le_of_not_lt more)]
      omega

theorem proved : Contract := by
  intro items min fuel enough bound
  obtain ⟨total, result, sum⟩ := visits items min bound fuel 0 [] 0 (Nat.zero_le _) (Nat.le_refl _) (by omega)
  exact ⟨total, by simpa [implementation, entry] using result, by simpa using sum⟩
