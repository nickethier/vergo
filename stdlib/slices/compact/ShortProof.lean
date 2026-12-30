import Contract
open Contract

-- A number that fits an int survives the round trip through a machine word.
theorem fits {w : Nat} (x : Int) (wide : 2 * Target.intLimit ≤ 2 ^ w)
    (low : -(Target.intLimit : Int) ≤ x) (high : x < Target.intLimit) : (BitVec.ofInt w x).toInt = x := by
  have wide' : (2 * (Target.intLimit : Int)) ≤ ((2 ^ w : Nat) : Int) := by exact_mod_cast wide
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

macro "fit" x:term : tactic => `(tactic| (
  rewrite [fits $x ?_ (by omega) (by omega)]
  rotate_left
  · decide))

theorem compares (rel : List Bool) (width a b : BitVec 32) (short : rel.length < Target.intLimit) :
    Callee0.implementation rel width a b = .done (related rel width a b) := by
  have product : a.toNat * width.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have sum : ((BitVec.ofNat 64 a.toNat) * (BitVec.ofNat 64 width.toNat) + BitVec.ofNat 64 b.toNat).toNat =
      a.toNat * width.toNat + b.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := width.toNat) (by omega),
      Nat.mod_eq_of_lt (a := b.toNat) (by omega), Nat.mod_eq_of_lt (a := a.toNat * width.toNat) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have size : (BitVec.ofInt 64 (rel.length : Int)).toNat = rel.length := by
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    simp only [Target.intLimit] at short; omega
  unfold Callee0.implementation Callee0.Callee0.implementation related
  simp only [Vergo.Outcome.bind, BitVec.lt_def, sum, size]
  by_cases inside : a.toNat * width.toNat + b.toNat < rel.length
  · rw [if_pos inside]
    -- With an int of 32 bits, Go first turns the position, a uint64, into an int.
    first
      | (have small : BitVec.ofNat 64 a.toNat * BitVec.ofNat 64 width.toNat + BitVec.ofNat 64 b.toNat ≤ 2147483647 := by
           rw [BitVec.le_def, sum]; simp only [Target.intLimit] at short; simp; omega
         simp only [small, if_true, sum])
      | skip
    rw [← BitVec.ofInt_natCast]
    fit ((a.toNat * width.toNat + b.toNat : Nat) : Int)
    rw [if_pos (by omega), Int.toNat_natCast]
  · rw [if_neg inside, List.getElem?_eq_none (by omega)]; rfl

-- The element at i, or 0.
abbrev item (s : List (BitVec 32)) (i : Nat) : BitVec 32 := (s[i]?).getD 0

theorem drop_item (s : List (BitVec 32)) (i : Nat) (h : i < s.length) : s.drop i = item s i :: s.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [item, h]

-- The loop has looked at the elements before k+1, and out has what it kept.
theorem keeps (list : List (BitVec 32)) (rel : List Bool) (width : BitVec 32) (s out : List (BitVec 32))
    (short : s.length < Target.intLimit) (table : rel.length < Target.intLimit) (k fuel : Nat)
    (c : k < s.length) (enough : s.length - k < fuel) :
    run list rel width fuel out k s s.length =
      .done (out ++ rest (related rel width) (item s k) (s.drop (k + 1))) := by
  induction fuel generalizing k out with
  | zero => omega
  | succ f ih =>
    unfold run step
    simp only [show (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) by omega]
    fit ((k + 1 : Nat) : Int)
    by_cases more : k + 1 < s.length
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [show ((k + 1 : Nat) : Int) - 1 = k by omega]
      fit (k : Int)
      rw [if_pos (by omega), compares _ _ _ _ table]
      simp only [Vergo.Outcome.bindOr, Int.toNat_natCast]
      rw [drop_item s (k + 1) more, rest]
      by_cases same : related rel width (item s (k + 1)) (item s k) = true
      · simp only [same, if_true]
        exact ih out (k + 1) more (by omega)
      · simp only [same, Bool.false_eq_true, if_false]
        rw [ih _ (k + 1) more (by omega)]
        simp [item]
    · rw [if_neg (by omega), List.drop_eq_nil_of_le (by omega)]
      simp [rest]

theorem proved : Contract := by
  intro list rel width short table
  refine ⟨list.length + 2, fun fuel enough => ?_⟩
  unfold implementation entry
  rw [if_pos (by omega)]
  simp only [List.nil_append, Int.toNat_zero, List.take_zero, List.drop_zero]
  match list, short, enough with
  | [], _, enough =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rfl
  | x :: xs, short, enough =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold run step
    simp only [show (1 : Int) + (-1) = 0 by omega]
    fit (0 : Int)
    rw [if_pos (by simp only [List.length_cons]; omega), if_pos (by simp only [List.length_cons]; omega), if_pos rfl]
    have := keeps (x :: xs) rel width (x :: xs) [x] short table 0 f (by simp) (by omega)
    simpa [compact, item] using this
