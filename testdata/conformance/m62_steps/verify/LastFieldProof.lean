import Contract

private theorem index (s : List (BitVec 8)) :
    Callee0.Callee0.Callee0.implementation s = Vergo.indexByte s 44 :=
  by first | exact Vergo.indexByte_self s 44 | rfl -- Go 1.26 has no check before the search.

private theorem next (w i : Nat) (wide : 32 ≤ w) (small : i < 2147483648 - 1) :
    (BitVec.ofInt w (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

/-- strings.Cut either finds no comma, or splits the string around the first. -/
private theorem cut (s : List (BitVec 8)) (small : s.length < 2147483648) :
    (Callee0.implementation s = .done (s, [], false) ∧ 44 ∉ s) ∨
      ∃ before after, Callee0.implementation s = .done (before, after, true) ∧
        s = before ++ 44 :: after := by
  simp only [Callee0.implementation, Callee0.Callee0.implementation, index]
  rcases Vergo.indexByte_spec s 44 with ⟨none, missing⟩ | ⟨i, some, inside, _, _, split⟩
  · refine .inl ⟨?_, missing⟩
    rw [none]
    rfl
  · refine .inr ⟨s.take i, s.drop (i + 1), ?_, split.symm⟩
    rw [some, next _ i (by decide) (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp [Vergo.Outcome.bind]

private theorem visits (input : List (BitVec 8)) (fuel : Nat) (s : List (BitVec 8))
    (small : s.length < 2147483648) (h : s.length < fuel) :
    ∃ before last, run input fuel s = .done last ∧ 44 ∉ last ∧
      s = before ++ last ∧ (before = [] ∨ before.getLast? = some 44) := by
  induction fuel generalizing s with
  | zero => omega
  | succ f ih =>
    rcases cut s small with ⟨call, missing⟩ | ⟨before, after, call, split⟩
    · refine ⟨[], s, ?_, missing, rfl, .inl rfl⟩
      rw [run, step, call]
      rfl
    · have shorter : after.length < s.length := by
        rw [split, List.length_append, List.length_cons]
        omega
      obtain ⟨front, last, result, missing, rest, ending⟩ := ih after (by omega) (by omega)
      refine ⟨before ++ 44 :: front, last, ?_, missing, ?_, .inr ?_⟩
      · rw [run, step, call]
        exact result
      · rw [split, rest]
        simp
      · rcases ending with empty | ending
        · simp [empty]
        · simp [List.getLast?_append, List.getLast?_cons, ending]

theorem proved : Contract := fun s fuel small h => visits s fuel s small h
