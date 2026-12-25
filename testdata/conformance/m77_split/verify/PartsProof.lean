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
    Callee0.Callee0.Callee1.implementation s = Vergo.indexByte s 58 := by
  by_cases only : [58] = s
  · subst only
    rfl
  · first
    | rfl
    | exact if_neg only

/-- Without another separator, or at the limit, the rest is the last part. -/
private theorem last (s rest : List (BitVec 8)) (i m : Nat) (xs : List (List (BitVec 8)))
    (inside : i < xs.length) (h : xs.length < 2147483648) (stop : ¬ i < m ∨ 58 ∉ rest) :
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
    (inside : i < xs.length) (h : xs.length < 2147483648) (more : i < m) (first : 58 ∉ a)
    (short : (a ++ 58 :: b).length < 2147483648) :
    Callee0.Callee0.step s (a ++ 58 :: b) i xs m = .next b ((i + 1 : Nat) : Int) (xs.set i a) m := by
  have after : (a ++ 58 :: b).drop (a.length + 1) = b := by simp [List.drop_append]
  have front : (a ++ 58 :: b).take a.length = a := by simp
  have size : (a ++ 58 :: b).length = a.length + (b.length + 1) := by simp
  generalize whole : a ++ 58 :: b = t at *
  have found : Callee0.Callee0.Callee1.implementation t = (a.length : Int) := by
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

private theorem visits (s : List (BitVec 8)) (fuel i m : Nat) (rest : List (BitVec 8)) (xs : List (List (BitVec 8)))
    (short : rest.length < 2147483648) (h : xs.length < 2147483648) (enough : rest.length < fuel)
    (parts : i + rest.count 58 = m) (room : xs.length = m + 1) :
    ∃ out, Callee0.Callee0.run s fuel rest i xs m = .done out ∧ out.length = m + 1 := by
  induction fuel generalizing i rest xs with
  | zero => omega
  | succ f ih =>
    rw [Callee0.Callee0.run]
    by_cases some : 58 ∈ rest
    · obtain ⟨a, b, whole, first⟩ := split 58 rest some
      have none : a.count 58 = 0 := List.count_eq_zero.mpr first
      have size : rest.length = a.length + (b.length + 1) := by simp [whole]
      have count : rest.count 58 = b.count 58 + 1 := by
        rw [whole, List.count_append, none, List.count_cons_self, Nat.zero_add]
      have cuts := cut s a b i m xs (by omega) h (by omega) first (by rw [← whole]; exact short)
      rw [← whole] at cuts
      rw [cuts]
      exact ih (i + 1) b (xs.set i a) (by omega) (by simpa using h) (by omega) (by omega) (by simpa using room)
    · have none : rest.count 58 = 0 := List.count_eq_zero.mpr some
      rw [last s rest i m xs (by omega) h (.inr some)]
      exact ⟨_, rfl, by simp; omega⟩

theorem proved : Contract := by
  intro record fuel short enough
  have most : record.count 58 ≤ record.length := List.count_le_length
  have start : Callee0.Callee0.entry record =
      .next record ((0 : Nat) : Int) (List.replicate (record.count 58 + 1) []) (record.count 58 : Int) := by
    have counted : Callee0.Callee0.Callee0.implementation record = (record.count 58 : Int) := rfl
    rw [Callee0.Callee0.entry, counted, next _ record.length (by decide) (by omega), next _ (record.count 58) (by decide) (by omega)]
    have fewer : min ((record.count 58 + 1 : Nat) : Int) ((record.length + 1 : Nat) : Int) = ((record.count 58 + 1 : Nat) : Int) := by omega
    first
      | rw [fewer]
      | rw [if_neg (show ¬ ((record.count 58 + 1 : Nat) : Int) > ((record.length + 1 : Nat) : Int) by omega)]
    rw [before _ _ (by decide) (by omega), if_pos ⟨by omega, by omega⟩]
    rfl
  obtain ⟨out, result, size⟩ := visits record fuel 0 (record.count 58) record (List.replicate (record.count 58 + 1) [])
    (by omega) (by rw [List.length_replicate]; omega) enough (by omega) (by simp)
  have called : Callee0.Callee0.implementation record fuel = .done out := by
    rw [Callee0.Callee0.implementation, start]
    exact result
  rw [implementation, Callee0.implementation, called, ← size]
  rfl
