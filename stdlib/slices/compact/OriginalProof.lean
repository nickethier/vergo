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

theorem take_item (s : List (BitVec 32)) (i : Nat) (h : i < s.length) : s.take (i + 1) = s.take i ++ [item s i] := by
  rw [List.take_succ]; simp [item, h]

section
variable (list : List (BitVec 32)) (rel : List Bool) (width : BitVec 32)

-- The last loop sets the elements from k on to 0.
theorem clears (k n : Nat) (short : n < Target.intLimit) (kn : k ≤ n) (fuel i : Nat) (s : List (BitVec 32))
    (len : s.length = n) (le : i ≤ n - k) (enough : n - k - i < fuel) :
    run list rel width fuel true false ((i : Int) - 1) k ((n - k : Nat) : Int) ⟨s⟩ = .done (s.take k) := by
  induction fuel generalizing i s with
  | zero => omega
  | succ f ih =>
    unfold run step
    simp only [if_true, show (1 : Int) + ((i : Int) - 1) = i by omega]
    fit (i : Int)
    by_cases more : i < n - k
    · rw [if_pos (by omega)]
      fit ((k : Int) + i)
      rw [if_pos (by omega), if_pos (by omega)]
      have := ih (i + 1) (s.set (k + i) 0) (by simpa using len) (by omega) (by omega)
      simp only [show ((i + 1 : Nat) : Int) - 1 = i by omega] at this
      simp only [show ((k : Int) + i).toNat = k + i by omega]
      rw [this, List.take_set_of_le (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
      simp

-- The loop that moves elements down. It has kept k of them, and compares the one
-- at p+1 with the one at p. From p on, nothing has changed yet.
theorem moves (n : Nat) (short : n < Target.intLimit) (table : rel.length < Target.intLimit) (start k p fuel : Nat)
    (s : List (BitVec 32)) (len : s.length = n) (a : start ≤ p) (b : k ≤ p) (c : p < n) (enough : (n - p) + n + 2 < fuel) :
    run list rel width fuel false true start k ((p + 1 - start : Nat) : Int) ⟨s⟩ =
      .done (s.take k ++ rest (related rel width) (item s p) (s.drop (p + 1))) := by
  induction fuel generalizing k p s with
  | zero => omega
  | succ f ih =>
    unfold run step
    simp only [Bool.false_eq_true, if_true, if_false]
    fit ((s.length : Int) - start)
    by_cases more : p + 1 < n
    · rw [if_pos (by omega)]
      simp only [show (start : Int) + ((p + 1 - start : Nat) : Int) = ((p + 1 : Nat) : Int) by omega]
      fit ((p + 1 : Nat) : Int)
      simp only [show ((p + 1 : Nat) : Int) - 1 = p by omega]
      fit (p : Int)
      rw [if_pos (by omega), if_pos (by omega), compares _ _ _ _ table]
      simp only [Vergo.Outcome.bindOr, Int.toNat_natCast]
      simp only [show (1 : Int) + ((p + 1 - start : Nat) : Int) = ((p + 1 + 1 - start : Nat) : Int) by omega]
      fit ((p + 1 + 1 - start : Nat) : Int)
      rw [drop_item s (p + 1) (by omega), rest]
      by_cases same : related rel width (item s (p + 1)) (item s p) = true
      · simp only [same, if_true]
        exact ih k (p + 1) s len (by omega) (by omega) (by omega) (by omega)
      · simp only [same, Bool.false_eq_true, if_false]
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        fit ((1 : Int) + k)
        have := ih (k + 1) (p + 1) (s.set k (item s (p + 1))) (by simpa using len) (by omega) (by omega) (by omega) (by omega)
        simp only [show ((1 : Int) + k) = ((k + 1 : Nat) : Int) by omega]
        rw [this, take_item _ k (by simp; omega), List.take_set_of_le (by omega), List.drop_set_of_lt (by omega)]
        have one : item (s.set k (item s (p + 1))) k = item s (p + 1) := by
          simp [item, show k < s.length by omega]
        have two : item (s.set k (item s (p + 1))) (p + 1) = item s (p + 1) := by
          simp only [item]; rw [List.getElem?_set_ne (by omega)]
        rw [one, two]; simp
    · rw [if_neg (by omega), if_pos (by omega)]
      have := clears list rel width k n short (by omega) f 0 s len (by omega) (by omega)
      simp only [show ((0 : Nat) : Int) - 1 = -1 by omega] at this
      simp only [List.length_drop, List.length_take, Int.toNat_natCast, Nat.min_self, len]
      rw [this, List.drop_eq_nil_of_le (by omega)]; simp [rest]

-- The first loop looks for the first element to remove. It has kept k elements.
theorem searches (n : Nat) (short : n < Target.intLimit) (table : rel.length < Target.intLimit) (k fuel : Nat)
    (s : List (BitVec 32)) (len : s.length = n) (c : k < n) (enough : (n - k) + 2 * n + 4 < fuel) :
    run list rel width fuel false false ((k + 1 : Nat) : Int) 0 0 ⟨s⟩ =
      .done (s.take (k + 1) ++ rest (related rel width) (item s k) (s.drop (k + 1))) := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    unfold run step
    simp only [Bool.false_eq_true, if_false]
    by_cases more : k + 1 < n
    · rw [if_pos (by omega), if_pos (by omega)]
      simp only [show ((k + 1 : Nat) : Int) - 1 = k by omega]
      fit (k : Int)
      rw [if_pos (by omega), compares _ _ _ _ table]
      simp only [Vergo.Outcome.bindOr, Int.toNat_natCast]
      rw [drop_item s (k + 1) (by omega), rest]
      by_cases same : related rel width (item s (k + 1)) (item s k) = true
      · simp only [same, if_true]
        have := moves list rel width n short table (k + 1) (k + 1) (k + 1) f s len (by omega) (by omega) (by omega) (by omega)
        simp only [show k + 1 + 1 - (k + 1) = 1 by omega] at this
        exact this
      · simp only [same, Bool.false_eq_true, if_false]
        simp only [show (1 : Int) + ((k + 1 : Nat) : Int) = ((k + 1 + 1 : Nat) : Int) by omega]
        fit ((k + 1 + 1 : Nat) : Int)
        rw [ih (k + 1) (by omega) (by omega), take_item s (k + 1) (by omega)]
        simp
    · rw [if_neg (by omega), List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)]
      simp [rest]
end

theorem proved : Contract := by
  intro list rel width short table
  refine ⟨3 * list.length + 5, fun fuel enough => ?_⟩
  unfold implementation entry
  simp only [List.nil_append]
  match list, short, enough with
  | [], _, _ => rfl
  | [x], _, _ => rfl
  | x :: y :: ys, short, enough =>
    rw [if_neg (by simp only [List.length_cons]; omega)]
    have := searches (x :: y :: ys) rel width _ short table 0 fuel (x :: y :: ys) rfl (by simp) (by omega)
    simpa [compact, item] using this
