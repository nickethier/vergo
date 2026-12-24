import Contract

-- Each width uses its own lemma about the position.
set_option linter.unusedSimpArgs false

/-- What one visit of the loop in ParseUint does at a character: it goes on with
the next number, or it stops with an error. -/
private theorem visit (s : List (BitVec 8)) (n i : Nat) (c : BitVec 8) (small : n ≤ 65535)
    (len : s.length < 2147483648) (found : s[i]? = some c) :
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ n * 10 + (c.toNat - 48) ≤ 65535 then
      Callee0.Callee0.step s (BitVec.ofNat 64 n) ((i : Int) - 1) s s.length =
        .next (BitVec.ofNat 64 (n * 10 + (c.toNat - 48))) i s s.length
    else
      ∃ r code, 1 ≤ code ∧ code ≤ 2 ∧
        Callee0.Callee0.step s (BitVec.ofNat 64 n) ((i : Int) - 1) s s.length = .done r code := by
  have inside : i < s.length := (List.getElem?_eq_some_iff.mp found).1
  have wrap32 : (BitVec.ofInt 32 (1 + ((i : Int) - 1))).toInt = i := by
    simp only [BitVec.toInt_ofInt, Int.bmod]; omega
  have wrap64 : (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = i := by
    simp only [BitVec.toInt_ofInt, Int.bmod]; omega
  have byte := c.isLt
  have number : (BitVec.ofNat 64 n).toNat = n := by simp; omega
  have limit : ¬ BitVec.ofNat 64 n ≥ 1844674407370955162 := by
    simp only [ge_iff_le, BitVec.le_def, number]; simp; omega
  have lower : ∀ x : BitVec 8, 97 ≤ x → x ≤ 122 → x - 97 + 10 ≥ 10 := by decide
  unfold Callee0.Callee0.step
  simp only [wrap32, wrap64, Int.toNat_natCast, found, Option.getD_some, limit, if_false,
    if_pos (show (i : Int) < s.length by omega), if_pos (show 0 ≤ (i : Int) ∧ (i : Int) < s.length by omega)]
  clear wrap32 wrap64
  by_cases digit : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · have low : (48 : BitVec 8) ≤ c := by simp [BitVec.le_def]; omega
    have high : c ≤ 57 := by simp [BitVec.le_def]; omega
    have line : ¬ c = 95 := by intro h; subst h; simp at digit
    have value : (c - 48).toNat = c.toNat - 48 := by simp [BitVec.toNat_sub]; omega
    have ten : ¬ c - 48 ≥ 10 := by simp only [ge_iff_le, BitVec.le_def, value]; simp; omega
    have next : BitVec.ofNat 64 n * 10 + BitVec.ofNat 64 (c.toNat - 48) = BitVec.ofNat 64 (n * 10 + (c.toNat - 48)) := by
      simp [BitVec.ofNat_add, BitVec.ofNat_mul]
    have whole : (BitVec.ofNat 64 (n * 10 + (c.toNat - 48))).toNat = n * 10 + (c.toNat - 48) := by
      rw [BitVec.toNat_ofNat]; omega
    have part : (BitVec.ofNat 64 n * 10).toNat = n * 10 := by
      rw [BitVec.toNat_mul, number]; simp; omega
    have grows : ¬ BitVec.ofNat 64 (n * 10 + (c.toNat - 48)) < BitVec.ofNat 64 n * 10 := by
      rw [BitVec.lt_def, whole, part]; omega
    simp only [low, high, line, value, ten, next, grows, if_true, if_false, digit, true_and]
    by_cases fits : n * 10 + (c.toNat - 48) ≤ 65535
    · have : ¬ BitVec.ofNat 64 (n * 10 + (c.toNat - 48)) > 65535 := by
        rw [gt_iff_lt, BitVec.lt_def, whole]; simp; omega
      simp only [this, fits, if_true, if_false]
    · have : BitVec.ofNat 64 (n * 10 + (c.toNat - 48)) > 65535 := by
        rw [gt_iff_lt, BitVec.lt_def, whole]; simp; omega
      simp only [this, fits, if_true, if_false]
      exact ⟨_, _, by decide, by decide, rfl⟩
  · rw [if_neg (by omega)]
    have other : ¬ (48 ≤ c ∧ c ≤ 57) := by simp only [BitVec.le_def]; simp; omega
    generalize Callee0.Callee0.Callee0.implementation c = x
    have letter : 97 ≤ x → x ≤ 122 → (x - 97 + 10 ≥ 10) = True := fun a b => eq_true (lower x a b)
    have stop : ∀ code : Int, 1 ≤ code → code ≤ 2 → ∀ r : BitVec 64, ∃ r' code', 1 ≤ code' ∧ code' ≤ 2 ∧
        (Callee0.Callee0.Step.done r code) = .done r' code' := fun code a b r => ⟨r, code, a, b, rfl⟩
    have first := stop 2 (by decide) (by decide)
    rcases Decidable.not_and_iff_or_not.mp other with low | high <;>
      by_cases a : 97 ≤ x <;> by_cases b : x ≤ 122 <;>
      simp only [*, if_true, if_false, ite_self]

private theorem scan (s : List (BitVec 8)) (len : s.length < 2147483648) (rest : List (BitVec 8)) :
    ∀ (i n fuel : Nat), n ≤ 65535 → i ≤ s.length → s.drop i = rest → rest.length < fuel →
      match number n rest with
      | some m => m ≤ 65535 ∧
          Callee0.Callee0.run s fuel (BitVec.ofNat 64 n) ((i : Int) - 1) s s.length = .done (BitVec.ofNat 64 m) 0
      | none => ∃ r code, 1 ≤ code ∧ code ≤ 2 ∧
          Callee0.Callee0.run s fuel (BitVec.ofNat 64 n) ((i : Int) - 1) s s.length = .done r code := by
  induction rest with
  | nil =>
    intro i n fuel small bound tail enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have done : s.length ≤ i := List.drop_eq_nil_iff.mp tail
    have wrap32 : (BitVec.ofInt 32 (1 + ((i : Int) - 1))).toInt = i := by
      simp only [BitVec.toInt_ofInt, Int.bmod]; omega
    have wrap64 : (BitVec.ofInt 64 (1 + ((i : Int) - 1))).toInt = i := by
      simp only [BitVec.toInt_ofInt, Int.bmod]; omega
    refine ⟨small, ?_⟩
    simp only [Callee0.Callee0.run, Callee0.Callee0.step, wrap32, wrap64,
      if_neg (show ¬ (i : Int) < s.length by omega)]
  | cons c rest ih =>
    intro i n fuel small bound tail enough
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at enough; omega⟩
    have found : s[i]? = some c := by rw [← List.head?_drop, tail]; rfl
    have inside : i < s.length := (List.getElem?_eq_some_iff.mp found).1
    have step := visit s n i c small len found
    rw [number]
    split at step
    · rename_i good
      rw [if_pos good]
      simp only [Callee0.Callee0.run, step]
      have := ih (i + 1) (n * 10 + (c.toNat - 48)) f good.2.2 inside
        (by rw [← List.drop_drop, tail]; rfl) (by simp at enough; omega)
      simpa using this
    · rename_i bad
      rw [if_neg bad]
      obtain ⟨r, code, low, high, stops⟩ := step
      exact ⟨r, code, low, high, by simp only [Callee0.Callee0.run, stops]⟩

/-- The function that wraps the error of ParseUint always returns one. -/
private theorem wrapped (s : List (BitVec 8)) (code : Int) (low : 1 ≤ code) (high : code ≤ 2) :
    Callee0.Callee1.implementation s code = .done true := by
  obtain rfl | rfl : code = 1 ∨ code = 2 := by omega
  all_goals
    cases s <;> simp [Callee0.Callee1.implementation, Callee0.Callee1.Callee0.implementation,
      Callee0.Callee1.Callee1.implementation, Callee0.Callee1.Callee0.Callee0.implementation,
      Callee0.Callee1.Callee1.Callee0.implementation, Vergo.Outcome.bind]
  all_goals rw [if_neg (by omega)]

private theorem failed (s : List (BitVec 8)) (fuel : Nat) (r : BitVec 64) (code : Int) (low : 1 ≤ code)
    (high : code ≤ 2) (stops : Callee0.Callee0.implementation s fuel = .done r code) :
    implementation s fuel = .done 0 true := by
  have : code ≠ 0 := by omega
  rw [implementation, Callee0.implementation, stops]
  change Vergo.Run.bind (ran0 (if code ≠ 0 then _ else _)) _ _ _ = _
  rw [if_pos this, wrapped s code low high]
  rfl

theorem proved : Contract := by
  intro s fuel len enough
  cases s with
  | nil => exact failed [] fuel 0 2 (by decide) (by decide) rfl
  | cons c rest =>
    have all := scan (c :: rest) len (c :: rest) 0 0 fuel (by omega) (by omega) rfl enough
    have start : Callee0.Callee0.implementation (c :: rest) fuel =
        Callee0.Callee0.run (c :: rest) fuel 0 (-1) (c :: rest) (c :: rest).length := by
      simp only [Callee0.Callee0.implementation, Callee0.Callee0.entry, reduceCtorEq, if_false]
    cases h : number 0 (c :: rest) with
    | none =>
      rw [h] at all
      obtain ⟨r, code, low, high, stops⟩ := all
      exact failed _ fuel r code low high (start.trans stops)
    | some m =>
      rw [h] at all
      have result := start.trans all.2
      have small := all.1
      have value : (BitVec.ofNat 64 m).toNat = m := by rw [BitVec.toNat_ofNat]; omega
      have same : (BitVec.ofNat 64 m).toInt = m := by rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod]; omega
      have same32 : (BitVec.ofNat 32 m).toInt = m := by rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.bmod]; omega
      rw [implementation, Callee0.implementation, result]
      change Step.done (BitVec.ofNat _ (BitVec.ofNat 64 m).toNat).toInt false = .done m false
      simp only [value, same, same32]
