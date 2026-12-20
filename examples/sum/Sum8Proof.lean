import Contract

-- The final exit test consumes one visit after the last addition.
theorem proved : Contract := by
  intro n hn
  refine ⟨prefixSum n % 256, ?_, rfl⟩
  have inv (fuel i : Nat) (le : i ≤ n) (remaining : n - i < fuel) :
      run n fuel (prefixSum i % 256) i = some (prefixSum n % 256) := by
    induction fuel generalizing i with
    | zero => omega
    | succ f ih =>
      rw [run, step]
      by_cases more : i < n
      · rw [if_pos more, Nat.mod_eq_of_lt (show i + 1 < 256 by omega),
            Nat.mod_add_mod]
        exact ih (i+1) more (by omega)
      · rw [if_neg more]
        have hi : i = n := by omega
        subst i
        rfl
  exact inv 256 0 (Nat.zero_le _) (by omega)
