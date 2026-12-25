import Contract

theorem dedup_short {α : Type} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => by simp
  | b :: l => by
    have h : (l.filter fun c => !c == b).length ≤ l.length := List.length_filter_le _ _
    have := dedup_short (l.filter fun c => !c == b)
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    omega
termination_by l => l.length

theorem proved : Contract := by
  intro s short
  have size := dedup_short (s.map Prod.fst)
  rw [List.length_map] at size
  have rest : ∀ (n i : Nat) names, i + n = (s.map Prod.fst).eraseDups.length →
      run s (n + 1) names i = .done (names ++ (s.map Prod.fst).eraseDups.drop i) := by
    intro n
    induction n with
    | zero =>
      intro i names h
      rw [run, step, if_neg (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
    | succ n ih =>
      intro i names h
      have next : (1 + (i : Int)) = ((i + 1 : Nat) : Int) := by omega
      rw [run, step, if_pos (by omega)]
      simp only [next, BitVec.toInt_ofInt, Int.bmod_def]
      rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
      rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons (by omega : i < _)]
      simp [List.getElem?_eq_getElem (by omega : i < (s.map Prod.fst).eraseDups.length)]
  exact ⟨_, by simpa [implementation, entry] using rest _ 0 [] (Nat.zero_add _)⟩
