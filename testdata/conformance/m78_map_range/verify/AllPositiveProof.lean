import Contract

theorem mem_dedup {a : Int} : ∀ {l : List Int}, a ∈ l → a ∈ l.eraseDups
  | b :: l, h => by
    have : (l.filter fun c => !c == b).length < (b :: l).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.mem_cons]
    by_cases e : a = b
    · exact .inl e
    · refine .inr (mem_dedup (List.mem_filter.2 ⟨?_, by simp [e]⟩))
      exact (List.mem_cons.1 h).resolve_left e
termination_by l => l.length

theorem dedup_short : ∀ l : List Int, l.eraseDups.length ≤ l.length
  | [] => by simp
  | b :: l => by
    have h : (l.filter fun c => !c == b).length ≤ l.length := List.length_filter_le _ _
    have := dedup_short (l.filter fun c => !c == b)
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    omega
termination_by l => l.length

theorem lookup_key {k n : Int} : ∀ {m : List (Int × Int)}, m.lookup k = some n → k ∈ m.map Prod.fst
  | (a, b) :: m, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; simp [eq_of_beq e]
    · exact List.mem_cons_of_mem _ (lookup_key h)

theorem proved : Contract := by
  intro m k n short found low
  have size := dedup_short (m.map Prod.fst)
  rw [List.length_map] at size
  obtain ⟨i, inside, key⟩ := List.getElem_of_mem (mem_dedup (lookup_key found))
  have at_i : ((m.map Prod.fst).eraseDups[i]?).getD 0 = k := by
    rw [List.getElem?_eq_getElem inside, key]; rfl
  -- The loop cannot pass the position of the key.
  have passes : ∀ fuel (s : Nat), s ≤ i → run m fuel s ≠ .done true := by
    intro fuel
    induction fuel with
    | zero => intro s _; simp [run]
    | succ fuel ih =>
      intro s before
      rw [run, step]
      split <;> rename_i e
      · split at e
        · split at e
          · simp at e
          · rename_i positive
            have : s ≠ i := by
              intro same
              subst same
              rw [Int.toNat_natCast, at_i, found] at positive
              exact positive low
            have next : (1 + (s : Int)) = ((s + 1 : Nat) : Int) := by omega
            injection e with e
            rw [← e, next, BitVec.toInt_ofInt, Int.bmod_def]
            rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos (by omega)]
            exact ih (s + 1) (by omega)
        · simp at e
      · split
        · split <;> simp
        · omega
  intro fuel
  exact passes fuel 0 (Nat.zero_le _)
