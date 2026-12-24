import Contract

private theorem visits (s : List (BitVec 8)) (small : s.length < 2147483648) (fuel i : Nat)
    (inside : i ≤ s.length) (enough : s.length - i < fuel) (clean : 44 ∉ s.take i) :
    ∃ field rest, run s fuel i = .done field rest ∧ field ++ rest = s ∧
      44 ∉ field ∧ (rest = [] ∨ rest.head? = some 44) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases more : i < s.length
    · by_cases comma : s[i] = 44#8
      · refine ⟨s.take i, s.drop i, ?_, List.take_append_drop i s, clean, .inr ?_⟩
        · simp [run, step, more, comma, inside]
        · simp [List.head?_drop, more, comma]
      · have next := ih (i + 1) more (by omega) (by
          rw [List.take_succ_eq_append_getElem more]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨clean, fun e => comma e.symm⟩)
        have same : (step s i) = .next ((i + 1 : Nat) : Int) := by
          simp only [step]
          rw [BitVec.toInt_ofInt, Int.bmod_def]
          simp [more, comma]
          split <;> omega
        rw [run, same]
        exact next
    · have full : i = s.length := by omega
      subst full
      refine ⟨s, [], ?_, List.append_nil s, by simpa using clean, .inl rfl⟩
      simp [run, step]

theorem proved : Contract := by
  intro s fuel enough small
  exact visits s small fuel 0 (Nat.zero_le _) (by omega) (by simp)
