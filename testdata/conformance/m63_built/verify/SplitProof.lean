import Contract

private theorem wrap64 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wrap32 {x : Int} (low : -2^31 ≤ x) (high : x < 2^31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem joined (sep : BitVec 8) (parts : List (List (BitVec 8))) (last : List (BitVec 8)) :
    [sep].intercalate (parts ++ [last]) = parts.flatMap (· ++ [sep]) ++ last := by
  induction parts with
  | nil => simp [List.intercalate]
  | cons part rest ih =>
    cases rest with
    | nil => simp [List.intercalate]
    | cons other others =>
      simp only [List.intercalate, List.cons_append, List.intersperse_cons₂, List.flatten_cons,
        List.flatMap_cons] at ih ⊢
      rw [ih]
      simp

private theorem visits (s : List (BitVec 8)) (sep : BitVec 8) (bound : s.length < 2147483648)
    (fuel start i : Nat) (parts : List (List (BitVec 8)))
    (order : start ≤ i) (inside : i ≤ s.length) (enough : s.length - i < fuel)
    (before : parts.flatMap (· ++ [sep]) = s.take start) (clean : ∀ part ∈ parts, sep ∉ part)
    (now : sep ∉ (s.take i).drop start) :
    ∃ all, run s sep fuel parts start i = .done all ∧
      [sep].intercalate all = s ∧ ∀ part ∈ all, sep ∉ part := by
  induction fuel generalizing start i parts with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    by_cases more : i < s.length
    · have here : s[i]?.getD 0 = s[i] := by simp [more]
      have longer : (s.take (i + 1)).drop start = (s.take i).drop start ++ [s[i]] := by
        rw [List.take_succ_eq_append_getElem more, List.drop_append_of_le_length (by simp; omega)]
      first
        | rw [wrap64 (by omega) (by omega)]
        | rw [wrap32 (by omega) (by omega)]
      rw [show (1 : Int) + i = (i + 1 : Nat) by omega]
      by_cases cut : s[i] = sep
      · obtain ⟨all, result, rest⟩ := ih (i + 1) (i + 1) (parts ++ [(s.take i).drop start])
          (Nat.le_refl _) more (by omega) (by
            rw [List.flatMap_append, before]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [← cut, ← longer]
            have := List.take_append_drop start (s.take (i + 1))
            rwa [List.take_take, Nat.min_eq_left (by omega)] at this)
          (by
            intro part member
            rcases List.mem_append.mp member with old | new
            · exact clean part old
            · rw [List.mem_singleton.mp new]; exact now)
          (by simp)
        exact ⟨all, by simpa [more, here, cut, order, inside] using result, rest⟩
      · obtain ⟨all, result, rest⟩ := ih start (i + 1) parts (by omega) more (by omega) before clean (by
          rw [longer]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨now, fun e => cut e.symm⟩)
        exact ⟨all, by simpa [more, here, cut] using result, rest⟩
    · have full : i = s.length := by omega
      subst full
      refine ⟨parts ++ [s.drop start], by simp [order], ?_, ?_⟩
      · rw [joined, before, List.take_append_drop]
      · intro part member
        rcases List.mem_append.mp member with old | new
        · exact clean part old
        · rw [List.mem_singleton.mp new]; simpa using now

theorem proved : Contract := by
  intro s sep fuel enough bound
  simpa [implementation, entry] using
    visits s sep bound fuel 0 0 [] (Nat.le_refl _) (Nat.zero_le _) (by omega) (by simp) (by simp) (by simp)
