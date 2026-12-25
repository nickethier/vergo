import Contract

private theorem small (w i : Nat) (wide : 32 ≤ w) (h : i < 2147483648) :
    (BitVec.ofInt w (i : Int)).toInt = (i : Int) := by
  have large : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) wide
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem next (w i : Nat) (wide : 32 ≤ w) (h : i < 2147483648 - 1) :
    (BitVec.ofInt w (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  rw [← small w (i + 1) wide (by omega)]
  congr 2
  omega

private theorem before (w i : Nat) (wide : 32 ≤ w) (h : i < 2147483648) :
    (BitVec.ofInt w (((i + 1 : Nat) : Int) - 1)).toInt = (i : Int) := by
  rw [← small w i wide h]
  congr 2
  omega

/-- The search returns the position of the first separator. -/
private theorem at_first (c : BitVec 8) (a b : List (BitVec 8)) (first : c ∉ a) :
    Vergo.indexByte (a ++ c :: b) c = (a.length : Int) := by
  have found : (a ++ c :: b).findIdx? (· == c) = some a.length := by
    induction a with
    | nil => simp [List.findIdx?_cons]
    | cons d a ih =>
      simp only [List.mem_cons, not_or] at first
      have other : (d == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm first.1)
      simp [List.findIdx?_cons, other, ih first.2]
  rw [Vergo.indexByte, found]

private theorem nowhere (c : BitVec 8) (s : List (BitVec 8)) (none : c ∉ s) : Vergo.indexByte s c = -1 := by
  have found : s.findIdx? (· == c) = Option.none := by
    rw [List.findIdx?_eq_none_iff]
    intro x member
    exact beq_eq_false_iff_ne.mpr fun same => none (same ▸ member)
  rw [Vergo.indexByte, found]

/-- Go 1.27 compares the string with the separator before it searches. -/
private theorem search (s : List (BitVec 8)) :
    Callee0.Callee0.Callee0.implementation s = Vergo.indexByte s 61 := by
  by_cases only : [61] = s
  · subst only
    rfl
  · first
    | rfl
    | exact if_neg only

/-- Without another separator, or at the limit, the rest is the last part. -/
private theorem last (s rest : List (BitVec 8)) (i m : Nat) (xs : List (List (BitVec 8)))
    (inside : i < xs.length) (h : xs.length < 2147483648) (stop : ¬ i < m ∨ 61 ∉ rest) :
    Callee0.Callee0.step s rest i xs m = .done ((xs.set i rest).take (i + 1)) := by
  have fits : i + 1 ≤ xs.length := inside
  have positive : (0 : Int) ≤ (i : Int) + 1 := by omega
  rw [Callee0.Callee0.step, next _ i (by decide) (by omega)]
  by_cases more : i < m
  · rw [search, nowhere _ _ (stop.resolve_left (· more))]
    simp [more, inside, positive]
    try omega
  · simp [more, inside, positive]
    try omega

/-- Before the limit, a visit cuts off the part before the next separator. -/
private theorem cut (s a b : List (BitVec 8)) (i m : Nat) (xs : List (List (BitVec 8)))
    (inside : i < xs.length) (h : xs.length < 2147483648) (more : i < m) (first : 61 ∉ a)
    (short : (a ++ 61 :: b).length < 2147483648) :
    Callee0.Callee0.step s (a ++ 61 :: b) i xs m = .next b ((i + 1 : Nat) : Int) (xs.set i a) m := by
  have after : (a ++ 61 :: b).drop (a.length + 1) = b := by simp [List.drop_append]
  have front : (a ++ 61 :: b).take a.length = a := by simp
  have size : (a ++ 61 :: b).length = a.length + (b.length + 1) := by simp
  generalize whole : a ++ 61 :: b = t at *
  have found : Callee0.Callee0.Callee0.implementation t = (a.length : Int) := by
    rw [search, ← whole, at_first _ a b first]
  rw [Callee0.Callee0.step, found, next _ i (by decide) (by omega), next _ a.length (by decide) (by omega),
    Int.zero_add, small _ a.length (by decide) (by omega)]
  have positive : ¬ (a.length : Int) < 0 := by omega
  have fits : a.length ≤ t.length := by omega
  simp only [Int.toNat_natCast, List.take_length, after, front, List.drop_zero, Int.toNat_zero]
  simp [more, inside, positive, fits]
  try omega

/-- Every string with a separator has a first one. -/
private theorem split (c : BitVec 8) (s : List (BitVec 8)) (some : c ∈ s) : ∃ a b, s = a ++ c :: b ∧ c ∉ a := by
  induction s with
  | nil => simp at some
  | cons d s ih =>
    by_cases here : d = c
    · exact ⟨[], s, by rw [here]; rfl, by simp⟩
    · obtain ⟨a, b, same, first⟩ := ih ((List.mem_cons.mp some).resolve_left (Ne.symm here))
      exact ⟨d :: a, b, by rw [same]; rfl, by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm here, first⟩⟩

theorem proved : Contract := by
  intro line fuel short enough
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  by_cases some : 61 ∈ line
  · obtain ⟨key, value, whole, first⟩ := split 61 line some
    have size : line.length = key.length + (value.length + 1) := by simp [whole]
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have result : Callee0.Callee0.implementation line (g + 1 + 1) = .done [key, value] := by
      have start : Callee0.Callee0.entry line = .next line ((0 : Nat) : Int) (List.replicate 2 []) ((1 : Nat) : Int) := by
        rw [Callee0.Callee0.entry, next _ line.length (by decide) (by omega)]
        have two : min 2 (((line.length + 1 : Nat)) : Int) = 2 := by omega
        first
          | rw [two]
          | rw [if_neg (show ¬ (2 : Int) > ((line.length + 1 : Nat) : Int) by omega)]
        rfl
      rw [Callee0.Callee0.implementation, start]
      simp only [Callee0.Callee0.run]
      have cuts := cut line key value 0 1 (List.replicate 2 []) (by decide) (by decide) (by decide) first (by rw [← whole]; omega)
      rw [← whole] at cuts
      rw [cuts]
      dsimp only
      rw [last line value 1 1 _ (by simp) (by simp) (.inl (by decide))]
      rfl
    refine ⟨key, value, true, ?_, by simpa using some, fun _ => ⟨whole, first⟩⟩
    rw [implementation, Callee0.implementation, result]
    rfl
  · refine ⟨[], [], false, ?_, by simpa using some, by simp⟩
    have result : Callee0.Callee0.implementation line (f + 1) = .done [line] := by
      obtain ⟨n, m, start, room, few⟩ : ∃ n m : Nat, Callee0.Callee0.entry line = .next line ((0 : Nat) : Int) (List.replicate n []) (m : Int) ∧ 0 < n ∧ n ≤ 2 := by
        by_cases empty : line.length = 0
        · obtain rfl : line = [] := List.eq_nil_of_length_eq_zero empty
          exact ⟨1, 0, rfl, by decide, by decide⟩
        · rw [Callee0.Callee0.entry, next _ line.length (by decide) (by omega)]
          have two : min 2 (((line.length + 1 : Nat)) : Int) = 2 := by omega
          first
            | rw [two]
            | rw [if_neg (show ¬ (2 : Int) > ((line.length + 1 : Nat) : Int) by omega)]
          exact ⟨2, 1, rfl, by decide, by decide⟩
      rw [Callee0.Callee0.implementation, start]
      show Callee0.Callee0.run line (f + 1) line ((0 : Nat) : Int) (List.replicate n []) (m : Int) = _
      rw [Callee0.Callee0.run, last line line 0 m _ (by simpa using room) (by simp; omega) (.inr some)]
      rcases n with _ | n
      · omega
      · simp [List.replicate_succ]
    rw [implementation, Callee0.implementation, result]
    rfl
