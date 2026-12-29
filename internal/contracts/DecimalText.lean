/- What strconv.Itoa and strconv.FormatInt return for base 10.

   Go writes the digits into an array from the back, two or eight at a time, with
   the help of a table. Its code differs between Go 1.26 and Go 1.27. The result
   is `decimal`, which the model of fmt.Sprintf uses too. This is proved here
   once, for a copy of each loop as Vergo models it. An int of the computer has
   `word` bits, which is 32 or 64. The tactics `decimal_go126` and `decimal_go127`
   show that the functions in a model are these copies. The tactics `appended_go126`
   and `appended_go127` do it for AppendUint.

   The definition and the facts from Decimal.lean come first. -/
namespace DecimalText
set_option linter.unusedSimpArgs false

abbrev Text := List (BitVec 8)

/-! ### Digits -/

/-- The last k digits of n. -/
def pad : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | k + 1, n => pad k (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)]

theorem pad_length (k n : Nat) : (pad k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [pad, List.length_append, ih]; rfl

theorem pad_add (k j n : Nat) : pad (k + j) n = pad k (n / 10 ^ j) ++ pad j n := by
  induction j generalizing n with
  | zero => simp [pad]
  | succ j ih =>
    rw [← Nat.add_assoc, pad, pad, ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 10, List.append_assoc]

/-- Digits without a zero in front. -/
theorem digits_pad (k n fuel : Nat) (rest : List (BitVec 8)) (low : k ≠ 0 → 10 ^ k ≤ n) (high : n < 10 ^ (k + 1)) (enough : k < fuel) :
    digits fuel n rest = pad (k + 1) n ++ rest := by
  induction k generalizing n fuel rest with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have : n < 10 := by simpa using high
    simp [digits, pad, this, Nat.mod_eq_of_lt this]
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have low := low (by omega)
    have : 0 < 10 ^ k := Nat.pow_pos (by omega)
    rw [Nat.pow_succ] at low high
    rw [digits, if_neg (by omega), ih (n / 10) fuel _ (fun _ => by omega) (by omega) (by omega), pad.eq_def (k + 1 + 1), List.append_assoc]; rfl

theorem natAbs_big (k n : Nat) (low : k ≠ 0 → 10 ^ k ≤ n) : k < n + 1 := by
  by_cases h : k = 0
  · omega
  · have := low h
    have : k < 10 ^ k := Nat.lt_pow_self (by omega)
    omega

theorem decimal_pad (k : Nat) (n : Int) (low : k ≠ 0 → 10 ^ k ≤ n.natAbs) (high : n.natAbs < 10 ^ (k + 1)) :
    decimal n = if n < 0 then 45 :: pad (k + 1) n.natAbs else pad (k + 1) n.natAbs := by
  rw [decimal, digits_pad k _ _ _ low high (natAbs_big _ _ low), List.append_nil]

theorem decimal_neg (n : Int) (h : n < 0) : decimal n = 45 :: decimal (n.natAbs : Int) := by
  rw [decimal, decimal, if_pos h, if_neg (by omega), Int.natAbs_natCast]

theorem drop_set (xs : List (BitVec 8)) (i : Nat) (c : BitVec 8) (h : i < xs.length) : (xs.set i c).drop i = c :: xs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp [List.drop_set]

theorem set_first (xs : List (BitVec 8)) (c : BitVec 8) (h : 0 < xs.length) : xs.set 0 c = c :: xs.drop 1 := by
  simpa using drop_set xs 0 c h

def pairs : List Nat := (List.range 256).map fun i => if 200 ≤ i then 0 else if i % 2 = 0 then 48 + i / 20 else 48 + i / 2 % 10

theorem pairs_at (x y : Nat) (h : x = y) (small : y < 200) : pairs[x]?.getD 0 = if y % 2 = 0 then 48 + y / 20 else 48 + y / 2 % 10 := by
  subst h
  rw [pairs, List.getElem?_map, List.getElem?_range (by omega)]; simp [show ¬ 200 ≤ x by omega]

/-- An int of Go has 32 or 64 bits. Every number here fits in both. -/
theorem wrap {word : Nat} (hword : word = 32 ∨ word = 64) (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt word x).toInt = x := by
  rcases hword with rfl | rfl <;> rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem tens (m : BitVec 32) (h : m.toNat < 100) : pairs[(BitVec.ofNat 8 (m * 2).toNat).toNat]?.getD 0 = 48 + m.toNat / 10 := by
  have e : (BitVec.ofNat 8 (m * 2).toNat).toNat = m.toNat * 2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl]; omega
  rw [pairs_at _ _ e (by omega), if_pos (by omega)]; omega
theorem ones (m : BitVec 32) (h : m.toNat < 100) : pairs[(BitVec.ofNat 8 (m * 2 + 1).toNat).toNat]?.getD 0 = 48 + m.toNat % 10 := by
  have e : (BitVec.ofNat 8 (m * 2 + 1).toNat).toNat = m.toNat * 2 + 1 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl, show (1 : BitVec 32).toNat = 1 from rfl]; omega
  rw [pairs_at _ _ e (by omega), if_neg (by omega)]; omega

theorem top (m : BitVec 32) (h : m.toNat < 10) : (48 + m).toNat = 48 + m.toNat := by
  rw [BitVec.toNat_add, show (48 : BitVec 32).toNat = 48 from rfl]; omega

/-- Bounds of numbers of 32 bits. -/
macro "below" : tactic => `(tactic| (
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  omega))

theorem digit_eq (a b : Nat) (h : a % 10 = b % 10) (ha : a < 10) : BitVec.ofNat 8 (48 + a) = BitVec.ofNat 8 (48 + b % 10) := by
  rw [← h, Nat.mod_eq_of_lt ha]

theorem pad_low (k n : Nat) : pad k (n % 10 ^ k) = pad k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [pad, pad, ← ih (n / 10), Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem quotient (n k : Nat) (h : n < 10 ^ (k + 8)) : n / 100000000 < 10 ^ k := by
  rw [Nat.pow_add] at h
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- The number of bits, from bounds of its high part. -/
theorem log_step (l : Nat) (h : 1 ≤ l ∧ l ≤ 64) : let k := l * 78913 / 262144
    k < 20 ∧ (k ≠ 0 → 10 ^ (k - 1) ≤ 2 ^ (l - 1)) ∧ 2 ^ l ≤ 10 ^ (k + 1) := by
  obtain ⟨h1, h2⟩ := h
  have : ∀ l : Fin 65, 1 ≤ l.val → let k := l.val * 78913 / 262144
    k < 20 ∧ (k ≠ 0 → 10 ^ (k - 1) ≤ 2 ^ (l.val - 1)) ∧ 2 ^ l.val ≤ 10 ^ (k + 1) := by decide +kernel
  exact this ⟨l, by omega⟩ h1

/-- The number of bits of each byte. -/
def bits : List Nat := (List.range 256).map fun b => if b < 1 then 0 else if b < 2 then 1 else if b < 4 then 2 else if b < 8 then 3
  else if b < 16 then 4 else if b < 32 then 5 else if b < 64 then 6 else if b < 128 then 7 else 8
theorem bits_at (b : Nat) (h : 0 < b) (small : b < 256) :
    let t := bits[b]?.getD 0
    1 ≤ t ∧ t ≤ 8 ∧ 2 ^ (t - 1) ≤ b ∧ b < 2 ^ t := by
  have : ∀ b : Fin 256, 0 < b.val → let t := bits[b.val]?.getD 0
      1 ≤ t ∧ t ≤ 8 ∧ 2 ^ (t - 1) ≤ b.val ∧ b.val < 2 ^ t := by decide +kernel
  exact this ⟨b, small⟩ h
/-- The number of bits of n from those of its top byte. -/
theorem bits_high (n s t : Nat) (h : 1 ≤ t ∧ t ≤ 8 ∧ 2 ^ (t - 1) ≤ n / 2 ^ s ∧ n / 2 ^ s < 2 ^ t) :
    2 ^ (s + t - 1) ≤ n ∧ n < 2 ^ (s + t) := by
  obtain ⟨h1, _, h2, h3⟩ := h
  have p := Nat.two_pow_pos s
  constructor
  · rw [show s + t - 1 = (t - 1) + s by omega, Nat.pow_add]
    exact (Nat.le_div_iff_mul_le p).mp h2
  · rw [Nat.add_comm, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul p).mp h3

theorem bits_all (x s p : Nat) (r : Int) (hs : s ≤ 56) (hp : p = 2 ^ s) (low : 0 < x / p) (high : x / p < 256)
    (hr : ∀ t, 1 ≤ t → t ≤ 8 → bits[x / p]?.getD 0 = t → r = (s + t : Nat)) :
    ∃ l : Nat, (1 ≤ l ∧ l ≤ 64) ∧ r = l ∧ 2 ^ (l - 1) ≤ x ∧ x < 2 ^ l := by
  obtain ⟨a, b, c, d⟩ := bits_at (x / p) low high
  exact ⟨_, ⟨by omega, by omega⟩, hr _ a b rfl, bits_high x s _ (by rw [← hp]; exact ⟨a, b, c, d⟩)⟩

/-- Finish a case of the search for the first bit of a number. -/
macro "bit_part" s:num p:num : tactic => `(tactic| (
  refine bits_all _ $s $p _ (by omega) (by decide) (by omega) (by omega) ?_
  simp (discharger := omega) only [Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.mod_eq_of_lt, Nat.div_one]
  intro t h1 h2 e
  simp only [e]
  clear e
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) with (e | e | e | e | e | e | e | e) <;> subst e <;> decide))
macro "bit_parts" : tactic => `(tactic|
  first
    | bit_part 0 1
    | bit_part 8 256
    | bit_part 16 65536
    | bit_part 24 16777216
    | bit_part 32 4294967296
    | bit_part 40 1099511627776
    | bit_part 48 281474976710656
    | bit_part 56 72057594037927936)

/-- The number of digits, from the number of bits. -/
theorem digits_of (x l : Nat) (h : 1 ≤ l ∧ l ≤ 64) (low : 2 ^ (l - 1) ≤ x) (high : x < 2 ^ l) :
    let k := l * 78913 / 262144
    k < 20 ∧ (x < 10 ^ k → 1 ≤ k ∧ 10 ^ (k - 1) ≤ x) ∧ x < 10 ^ (k + 1) := by
  obtain ⟨a, b, c⟩ := log_step l h
  refine ⟨a, fun small => ?_, by omega⟩
  by_cases zero : l * 78913 / 262144 = 0
  · rw [zero] at small; have := Nat.two_pow_pos (l - 1); omega
  · exact ⟨by omega, by have := b zero; omega⟩

theorem drop_two (xs : List (BitVec 8)) (i : Nat) (a b : BitVec 8) (h : i + 2 ≤ xs.length) :
    ((xs.set i a).set (i + 1) b).drop i = a :: b :: xs.drop (i + 2) := by
  rw [List.set_comm _ _ (by omega), drop_set _ _ _ (by rw [List.length_set]; omega), drop_set _ _ _ (by omega)]

theorem plus_zero (x : BitVec 32) : x + 0 = x := BitVec.add_zero x

def pairText : List (BitVec 8) := (pairs.take 200).map (BitVec.ofNat 8)
theorem text_at (x y : Nat) (h : x = y) (small : y < 200) : pairText[x]?.getD 0 = BitVec.ofNat 8 (if y % 2 = 0 then 48 + y / 20 else 48 + y / 2 % 10) := by
  subst h
  rw [pairText, pairs, List.getElem?_map, List.getElem?_take_of_lt small, List.getElem?_map, List.getElem?_range (by omega)]
  simp [show ¬ 200 ≤ x by omega]
theorem int_at {word : Nat} (hword : word = 32 ∨ word = 64) (m : Nat) (h : m < 200) : (BitVec.ofNat word m).toInt = (m : Int) := by
  rcases hword with rfl | rfl <;> rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat] <;> omega
theorem double (m : BitVec 32) (h : m.toNat < 100) : (m * 2).toNat = m.toNat * 2 := by
  rw [BitVec.toNat_mul, show (2 : BitVec 32).toNat = 2 from rfl]; omega
theorem double_one (m : BitVec 32) (h : m.toNat < 100) : (m * 2 + 1).toNat = m.toNat * 2 + 1 := by
  rw [BitVec.toNat_add, double m h, show (1 : BitVec 32).toNat = 1 from rfl]; omega
theorem text_tens (m : Nat) (h : m < 100) : pairText[m * 2]?.getD 0 = BitVec.ofNat 8 (48 + m / 10) := by
  rw [text_at _ _ rfl (by omega), if_pos (by omega)]; congr 2; omega
theorem text_ones (m : Nat) (h : m < 100) : pairText[m * 2 + 1]?.getD 0 = BitVec.ofNat 8 (48 + m % 10) := by
  rw [text_at _ _ rfl (by omega), if_neg (by omega)]; congr 2; omega

/-! ### Go 1.27 -/

set_option linter.unusedVariables false in
/-- One pass of the loop that writes digits. -/
def goWrite (word : Nat) {S : Type} (table : List Nat) (next : BitVec 64 → Int → Text → S) (done : Text → S) (panic : S) (s0 : BitVec 64) (s1 : Int) (s2 : Text) : S :=
    (if s1 ≥ 8 then (if 0 ≤ (BitVec.ofInt word (s1 - 1)).toInt ∧ (BitVec.ofInt word (s1 - 1)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1
    - 2)).toInt ∧ (BitVec.ofInt word (s1 - 2)).toInt < ((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    (((((BitVec.ofNat 32 (s0 % 100000000).toNat) % 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 -
    3)).toInt ∧ (BitVec.ofInt word (s1 - 3)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 - 4)).toInt ∧ (BitVec.ofInt word (s1 - 4)).toInt
    < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 - 5)).toInt ∧ (BitVec.ofInt word (s1 - 5)).toInt < (s2.length : Int) then (if 0 ≤
    (BitVec.ofInt word (s1 - 6)).toInt ∧ (BitVec.ofInt word (s1 - 6)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 - 7)).toInt ∧
    (BitVec.ofInt word (s1 - 7)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 - 8)).toInt ∧ (BitVec.ofInt word (s1 - 8)).toInt < (s2.length
    : Int) then (next (s0 / 100000000) (BitVec.ofInt word (s1 - 8)).toInt ((((((((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 (s0 % 100000000).toNat) % 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1
    - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 (s0 % 100000000).toNat) % 10000) % 100) * 2).toNat).toNat]?).getD
    0))).set (BitVec.ofInt word (s1 - 3)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 (s0 % 100000000).toNat) % 10000) /
    100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 4)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32
    (s0 % 100000000).toNat) % 10000) / 100) * 2).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 5)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 (s0 % 100000000).toNat) / 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1
    - 6)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 (s0 % 100000000).toNat) / 10000) % 100) * 2).toNat).toNat]?).getD
    0))).set (BitVec.ofInt word (s1 - 7)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 (s0 % 100000000).toNat) / 10000) /
    100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 8)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32
    (s0 % 100000000).toNat) / 10000) / 100) * 2).toNat).toNat]?).getD 0)))) else panic) else panic) else panic) else panic) else panic) else panic)
    else panic) else panic) else (if s1 ≥ 4 then (if 0 ≤ (BitVec.ofInt word (s1 - 1)).toInt ∧ (BitVec.ofInt word (s1 - 1)).toInt < (s2.length : Int) then
    (if 0 ≤ (BitVec.ofInt word (s1 - 2)).toInt ∧ (BitVec.ofInt word (s1 - 2)).toInt < ((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).length : Int) then (if 0 ≤
    (BitVec.ofInt word (s1 - 3)).toInt ∧ (BitVec.ofInt word (s1 - 3)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word (s1 - 4)).toInt ∧
    (BitVec.ofInt word (s1 - 4)).toInt < (s2.length : Int) then (if (BitVec.ofInt word (s1 - 4)).toInt ≥ 2 then (if 0 ≤ (BitVec.ofInt word ((BitVec.ofInt word
    (s1 - 4)).toInt - 1)).toInt ∧ (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 1)).toInt < (s2.length : Int) then (if 0 ≤ (BitVec.ofInt word
    ((BitVec.ofInt word (s1 - 4)).toInt - 2)).toInt ∧ (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 2)).toInt < (s2.length : Int) then (if
    (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 2)).toInt > 0 then (if 0 ≤ 0 ∧ 0 < (s2.length : Int) then (done (((((((s2.set (BitVec.ofInt
    word (s1 - 1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) * 2) + 1).toNat).toNat]?).getD
    0))).set (BitVec.ofInt word (s1 - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) *
    2).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 3)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) %
    10000) / 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 4)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    ((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2).toNat).toNat]?).getD 0))).set (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt -
    1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) / 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set
    (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) /
    10000) % 100) * 2).toNat).toNat]?).getD 0))).set (Int.toNat 0) (BitVec.ofNat 8 (48 + (((BitVec.ofNat 32 s0.toNat) / 10000) / 100)).toNat))) else
    panic) else (done ((((((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) %
    10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    ((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) * 2).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 3)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 -
    4)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2).toNat).toNat]?).getD 0))).set
    (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) /
    10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word ((BitVec.ofInt word (s1 - 4)).toInt - 2)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) / 10000) % 100) * 2).toNat).toNat]?).getD 0))))) else panic) else panic) else (if
    (BitVec.ofInt word (s1 - 4)).toInt > 0 then (if 0 ≤ 0 ∧ 0 < (s2.length : Int) then (done (((((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat
    (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word
    (s1 - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 10000) % 100) * 2).toNat).toNat]?).getD 0))).set
    (BitVec.ofInt word (s1 - 3)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2) +
    1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 4)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) %
    10000) / 100) * 2).toNat).toNat]?).getD 0))).set (Int.toNat 0) (BitVec.ofNat 8 (48 + ((BitVec.ofNat 32 s0.toNat) / 10000)).toNat))) else panic)
    else (done ((((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((((BitVec.ofNat 32 s0.toNat) % 10000) %
    100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 2)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32
    s0.toNat) % 10000) % 100) * 2).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 3)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    (((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 4)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 10000) / 100) * 2).toNat).toNat]?).getD 0)))))) else panic) else panic) else panic) else
    panic) else (if s1 ≥ 2 then (if 0 ≤ (BitVec.ofInt word (s1 - 1)).toInt ∧ (BitVec.ofInt word (s1 - 1)).toInt < (s2.length : Int) then (if 0 ≤
    (BitVec.ofInt word (s1 - 2)).toInt ∧ (BitVec.ofInt word (s1 - 2)).toInt < ((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 100) * 2) + 1).toNat).toNat]?).getD 0))).length : Int) then (if (BitVec.ofInt word (s1 -
    2)).toInt > 0 then (if 0 ≤ 0 ∧ 0 < (s2.length : Int) then (done (((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 2)).toInt.toNat
    (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((BitVec.ofNat 32 s0.toNat) % 100) * 2).toNat).toNat]?).getD 0))).set (Int.toNat 0) (BitVec.ofNat 8 (48 +
    ((BitVec.ofNat 32 s0.toNat) / 100)).toNat))) else panic) else (done ((s2.set (BitVec.ofInt word (s1 - 1)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((BitVec.ofNat 32 s0.toNat) % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (s1 - 2)).toInt.toNat
    (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((BitVec.ofNat 32 s0.toNat) % 100) * 2).toNat).toNat]?).getD 0))))) else panic) else panic) else (if s1 >
    0 then (if 0 ≤ 0 ∧ 0 < (s2.length : Int) then (done (s2.set (Int.toNat 0) (BitVec.ofNat 8 (48 + (BitVec.ofNat 32 s0.toNat)).toNat))) else panic)
    else (done s2)))))

section
variable {word : Nat} (hword : word = 32 ∨ word = 64) {S : Type} (next : BitVec 64 → Int → Text → S) (done : Text → S) (panic : S)
macro "refine_conj" : tactic => `(tactic| repeat' (apply And.intro))
include hword
theorem step8 (n : BitVec 64) (k : Nat) (xs : List (BitVec 8)) (hk : k + 8 ≤ 24) (hx : k + 8 ≤ xs.length) :
    ∃ ys : List (BitVec 8), goWrite word pairs next done panic n ((k + 8 : Nat) : Int) xs = next (n / 100000000) (k : Nat) ys ∧ ys.length = xs.length ∧ ys.drop k = pad 8 n.toNat ++ xs.drop (k + 8) := by
  have w1 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 1)).toInt = ((k + 7 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w2 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 2)).toInt = ((k + 6 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w3 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 3)).toInt = ((k + 5 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w4 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 4)).toInt = ((k + 4 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w5 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 5)).toInt = ((k + 3 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w6 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 6)).toInt = ((k + 2 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w7 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 7)).toInt = ((k + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w8 : (BitVec.ofInt word (((k + 8 : Nat) : Int) - 8)).toInt = ((k : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  unfold goWrite
  rw [if_pos (by omega)]
  simp only [w1, w2, w3, w4, w5, w6, w7, w8, List.length_set, Int.toNat_natCast]
  iterate 8 rw [if_pos (by omega)]
  refine ⟨_, rfl, by simp only [List.length_set], ?_⟩
  simp (discharger := first | omega | (simp only [List.length_set]; omega) | below) only [drop_set, tens, ones, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine digit_eq _ _ ?_ ?_ <;> omega
theorem last (n : BitVec 64) (k : Nat) (xs : List (BitVec 8)) (hk : k < 8) (hx : k ≤ xs.length) (hn : n.toNat < 10 ^ k) :
    goWrite word pairs next done panic n (k : Int) xs = done (pad k n.toNat ++ xs.drop k) := by
  rcases hword with rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Nat.reducePow] at hn
    unfold goWrite
    simp only [Int.cast_ofNat_Int, ge_iff_le, Int.reduceLE, Int.reduceLT, gt_iff_lt, if_true, if_false, Int.reduceSub, BitVec.reduceOfInt, BitVec.reduceToInt, Int.reduceToNat, true_and,
       List.length_set, Int.zero_lt_one]
    (repeat rw [if_pos (by omega)])
    refine congrArg done ?_
    simp (discharger := first | omega | (simp only [List.length_set]; omega) | below) only [set_first, drop_set, Nat.reduceAdd, tens, ones, top, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true, List.drop_zero]
    try simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
    try (refine_conj <;> refine digit_eq _ _ ?_ ?_ <;> omega)
theorem written (run : Nat → BitVec 64 → Int → Text → S)
    (goes : ∀ f n i xs m j ys, goWrite word pairs next done panic n i xs = next m j ys → run (f + 1) n i xs = run f m j ys)
    (ends : ∀ f n i xs ys, goWrite word pairs next done panic n i xs = done ys → run (f + 1) n i xs = done ys) (f k : Nat) (n : BitVec 64) (xs : List (BitVec 8)) (hf : k < 8 * f) (hk : k ≤ 24) (hx : k ≤ xs.length)
    (hn : n.toNat < 10 ^ k) : run f n (k : Int) xs = done (pad k n.toNat ++ xs.drop k) := by
  induction f generalizing k n xs with
  | zero => omega
  | succ f ih =>
    by_cases small : k < 8
    · exact ends _ _ _ _ _ (last hword next done panic n k xs small hx hn)
    · obtain ⟨k, rfl⟩ : ∃ m, k = m + 8 := ⟨k - 8, by omega⟩
      obtain ⟨ys, e, l, d⟩ := step8 hword next done panic n k xs hk hx
      have div : (n / 100000000).toNat = n.toNat / 100000000 := by rw [BitVec.toNat_udiv]; rfl
      rw [goes _ _ _ _ _ _ _ e, ih k (n / 100000000) ys (by omega) (by omega) (by omega) (by rw [div]; exact quotient _ _ hn), d, div, pad_add, List.append_assoc]
end

/-- bits.Len64 -/
def goBits (word : Nat) (table : List Nat) (x : BitVec 64) : Int :=
    (if x ≥ 4294967296 then (if ((x : BitVec 64) >>> (32 : Nat)) ≥ 65536 then (if ((((x : BitVec 64) >>> (32 : Nat)) : BitVec 64) >>> (16 : Nat)) ≥
    256 then (BitVec.ofInt word ((BitVec.ofInt word (8 + (BitVec.ofInt word (16 + 32)).toInt)).toInt + (BitVec.ofNat word (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((((x : BitVec 64) >>> (32 : Nat)) : BitVec 64) >>> (16 : Nat)) : BitVec 64) >>> (8 : Nat)).toNat).toNat]?).getD
    0)).toNat).toInt)).toInt else (BitVec.ofInt word ((BitVec.ofInt word (16 + 32)).toInt + (BitVec.ofNat word (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((x
    : BitVec 64) >>> (32 : Nat)) : BitVec 64) >>> (16 : Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt) else (if ((x : BitVec 64) >>> (32 : Nat))
    ≥ 256 then (BitVec.ofInt word ((BitVec.ofInt word (8 + 32)).toInt + (BitVec.ofNat word (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((((x : BitVec 64) >>>
    (32 : Nat)) : BitVec 64) >>> (8 : Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt else (BitVec.ofInt word (32 + (BitVec.ofNat word (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((x : BitVec 64) >>> (32 : Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt)) else (if x ≥ 65536 then (if ((x : BitVec
    64) >>> (16 : Nat)) ≥ 256 then (BitVec.ofInt word ((BitVec.ofInt word (8 + (BitVec.ofInt word (16 + 0)).toInt)).toInt + (BitVec.ofNat word (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 ((((x : BitVec 64) >>> (16 : Nat)) : BitVec 64) >>> (8 : Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt else
    (BitVec.ofInt word ((BitVec.ofInt word (16 + 0)).toInt + (BitVec.ofNat word (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((x : BitVec 64) >>> (16 :
    Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt) else (if x ≥ 256 then (BitVec.ofInt word ((BitVec.ofInt word (8 + 0)).toInt + (BitVec.ofNat word
    (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 ((x : BitVec 64) >>> (8 : Nat)).toNat).toNat]?).getD 0)).toNat).toInt)).toInt else (BitVec.ofInt word (0 +
    (BitVec.ofNat word (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 x.toNat).toNat]?).getD 0)).toNat).toInt)).toInt)))
def goLog (word : Nat) (x : Int) : Int :=
    (((BitVec.ofInt word (x * 78913)).toInt : Int) >>> (18 : Nat))
def goOne (b : Bool) : Int :=
    (if b then 1 else 0)
/-- The number of digits. -/
def goNumber (word : Nat) {O : Type} (table : List Nat) (done : Int → O) (panic : O) (d : BitVec 64) : O :=
    (if 0 ≤ (goLog word (goBits word table d)) ∧ (goLog word (goBits word table d)) < (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (BitVec
    8)).length : Int) then (done (BitVec.ofInt word ((goLog word (goBits word table d)) + (goOne (decide (d ≥ ((fun key : Int => (if key = 0 then 1 else if key =
    1 then 10 else if key = 2 then 100 else if key = 3 then 1000 else if key = 4 then 10000 else if key = 5 then 100000 else if key = 6 then 1000000
    else if key = 7 then 10000000 else if key = 8 then 100000000 else if key = 9 then 1000000000 else if key = 10 then 10000000000 else if key = 11
    then 100000000000 else if key = 12 then 1000000000000 else if key = 13 then 10000000000000 else if key = 14 then 100000000000000 else if key = 15
    then 1000000000000000 else if key = 16 then 10000000000000000 else if key = 17 then 100000000000000000 else if key = 18 then 1000000000000000000
    else 10000000000000000000 : BitVec 64)) (goLog word (goBits word table d)))))))).toInt) else panic)

theorem length_of {word : Nat} (hword : word = 32 ∨ word = 64) (x : BitVec 64) (h : 0 < x.toNat) : ∃ l : Nat, (1 ≤ l ∧ l ≤ 64) ∧ goBits word bits x = l ∧ 2 ^ (l - 1) ≤ x.toNat ∧ x.toNat < 2 ^ l := by
  have hx := x.isLt
  rcases hword with rfl | rfl <;> unfold goBits
  all_goals simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  all_goals repeat' split
  all_goals (simp only [Nat.not_le] at *; bit_parts)
theorem number_of {word : Nat} (hword : word = 32 ∨ word = 64) {O : Type} (done : Int → O) (panic : O) (x : BitVec 64) (h : 0 < x.toNat) : ∃ k : Nat, k < 20 ∧ goNumber word bits done panic x = done ((k + 1 : Nat) : Int) ∧ (k ≠ 0 → 10 ^ k ≤ x.toNat) ∧ x.toNat < 10 ^ (k + 1) := by
  obtain ⟨l, hl, e, low, high⟩ := length_of hword x h
  obtain ⟨a, b, c⟩ := digits_of _ l hl low high
  have log : goLog word (l : Int) = ((l * 78913 / 262144 : Nat) : Int) := by
    unfold goLog
    rw [wrap hword _ (by omega), Int.shiftRight_eq_div_pow]; omega
  unfold goNumber goOne
  simp only [e, log]
  generalize l * 78913 / 262144 = k at *
  rw [if_pos (by simp only [List.length_cons, List.length_nil]; omega)]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  clear low high e log hl
  by_cases big : 10 ^ k ≤ x.toNat
  · refine ⟨k, a, ?_, fun _ => big, c⟩
    rcases hword with rfl | rfl <;> rcases cases with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      · refine congrArg done ?_
        rw [if_pos (decide_eq_true (by exact big))]; rfl
  · obtain ⟨d, e⟩ := b (by omega)
    refine ⟨k - 1, by omega, ?_, fun _ => e, by rw [Nat.sub_add_cancel d]; omega⟩
    rcases hword with rfl | rfl <;> rcases cases with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      · refine congrArg done ?_
        rw [if_neg (fun h => big (by exact of_decide_eq_true h))]; first | rfl | omega

/-- What the functions do that Go 1.27 calls to write a number. -/
def parts127 (word : Lean.TSyntax `num) (model : Lean.TSyntax `ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let limit := inModel `indexLimit
  let two := inModel `Callee0.implementation
  let digits := inModel `Callee1.implementation
  let lengths := inModel `Callee1.Callee0.byteTable0
  let write := inModel `Callee2.implementation
  let step := inModel `Callee2.step
  let loop := inModel `Callee2.run
  let table := inModel `Callee2.byteTable0
  `(tactic| (
  have width : $limit = 2 ^ ($word - 1) := by decide
  have hword : $word = 32 ∨ $word = 64 := by decide
  have small : ∀ (i : Int) (h : 0 ≤ i ∧ i < 100), $two i = .done (decimal i) := by
    intro i h
    have : ∀ k : Fin 100, $two (k.val : Int) = .done (decimal (k.val : Int)) := by decide +kernel
    have := this ⟨i.toNat, by omega⟩
    rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
  have counts : ∀ (u : BitVec 64), $digits u = goNumber $word bits .done .panic u := by
    intro u
    rw [← (by decide +kernel : $lengths = bits)]; rfl
  have pass : ∀ (a : Text) (u n : BitVec 64) (i : Int) (xs : Text), $step a u n i xs = goWrite $word pairs .next .done .panic n i xs := by
    intro a u n i xs
    rw [← (by decide +kernel : $table = pairs)]; rfl
  have pads : ∀ (a : Text) (u : BitVec 64) (k f : Nat) (ha : a.length = k + 1) (hk : k < 20) (hu : u.toNat < 10 ^ (k + 1)) (hf : 4 ≤ f), $write a u f = .done (pad (k + 1) u.toNat) := by
    intro a u k f ha hk hu hf
    show $loop a u f u (a.length : Int) a = _
    rw [ha, written hword _ _ _ ($loop a u)
        (fun f n i xs m j ys h => by rw [$loop:ident, pass, h])
        (fun f n i xs ys h => by rw [$loop:ident, pass, h])
        f (k + 1) u a (by omega) (by omega) (by omega) hu, List.drop_of_length_le (by omega), List.append_nil]))

/-- Prove what the model of FormatInt in Go 1.27 returns. An
int has `word` bits, and `model` is the namespace of the model. -/
macro "decimal_go127 " word:num model:ident : tactic => do
  let parts ← parts127 word model
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let ran := inModel `ran2
  let format := inModel `implementation
  let done := Lean.mkIdent `Vergo.Outcome.done
  let bindOr := Lean.mkIdent `Vergo.Outcome.bindOr
  let bind := Lean.mkIdent `Vergo.Run.bind
  `(tactic| (
  $parts:tactic
  intro i h f hf
  unfold $format
  by_cases tiny : 0 ≤ i ∧ i < 100
  · rw [if_pos tiny.1, if_pos tiny.2]
    try rw [wrap hword _ (by omega)]
    rw [small i tiny]; rfl
  have nat : ∃ u : BitVec 64, u.toNat = i.natAbs ∧ u = if i < 0 then 0 - BitVec.ofInt 64 i else BitVec.ofInt 64 i := by
    refine ⟨_, ?_, rfl⟩
    split
    · rw [BitVec.toNat_sub, BitVec.toNat_ofInt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofInt]; omega
  obtain ⟨u, hu, e⟩ := nat
  obtain ⟨k, hk, count, low, high⟩ := number_of hword $done .panic u (by omega)
  rw [← counts] at count
  have hw : (BitVec.ofInt $word (1 + ((k + 1 : Nat) : Int))).toInt = ((k + 2 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have ha : (((List.replicate 24 0 : List (BitVec 8)).take (k + 2)).drop 1).length = k + 1 := by simp; omega
  have run := pads _ u k f ha hk high (by omega)
  have front : List.take 1 (List.replicate 24 (0 : BitVec 8)) = [0] := rfl
  have size := pad_length (k + 1) u.toNat
  rw [decimal_pad k i (by rw [← hu]; exact low) (by rw [← hu]; exact high), ← hu]
  by_cases neg : i < 0
  · rw [if_neg (by omega)]
    simp only [neg, if_true] at e ⊢
    rw [← e]
    simp only [count, $bindOr:ident, hw, Int.toNat_natCast, Int.reduceToNat, List.length_replicate, run, $ran:ident, $bind:ident, front, List.drop_zero, List.length_append, List.length_cons, List.length_nil, List.length_set, size,
      List.cons_append, List.nil_append, List.set_cons_zero, List.length_take, List.length_drop]
    (repeat rw [if_pos (by omega)])
    rw [List.take_succ_cons, List.take_left' size]
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [neg, if_false] at e ⊢
    rw [← e]
    simp only [count, $bindOr:ident, hw, Int.toNat_natCast, Int.reduceToNat, List.length_replicate, run, $ran:ident, $bind:ident, front, List.drop_zero, List.length_append, List.length_cons, List.length_nil, List.length_set, size,
      List.cons_append, List.nil_append, List.set_cons_zero, List.length_take, List.length_drop]
    (repeat rw [if_pos (by omega)])
    rw [List.take_succ_cons, List.take_left' size]; rfl))

/-- Prove that the model of AppendUint in Go 1.27 adds the digits to a text. -/
macro "appended_go127 " word:num model:ident : tactic => do
  let parts ← parts127 word model
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let ran := inModel `ran2
  let format := inModel `implementation
  let done := Lean.mkIdent `Vergo.Outcome.done
  let bindOr := Lean.mkIdent `Vergo.Outcome.bindOr
  let bind := Lean.mkIdent `Vergo.Run.bind
  `(tactic| (
  $parts:tactic
  intro dst u _ f hf
  unfold $format
  by_cases tiny : u.toNat < 100
  · rw [if_pos (BitVec.lt_def.mpr tiny), int_at hword _ (by omega), small _ (by omega)]; rfl
  obtain ⟨k, hk, count, low, high⟩ := number_of hword $done .panic u (by omega)
  rw [← counts] at count
  have ha : (((List.replicate 24 0 : List (BitVec 8)).take (k + 1)).drop 0).length = k + 1 := by simp; omega
  have run := pads _ u k f ha hk high (by omega)
  have size := pad_length (k + 1) u.toNat
  have value : decimal (u.toNat : Int) = pad (k + 1) u.toNat := by
    rw [decimal_pad k u.toNat (by simpa using low) (by simpa using high), if_neg (by omega), Int.natAbs_natCast]
  rw [value, if_neg (mt BitVec.lt_def.mp tiny)]
  simp only [count, $bindOr:ident, Int.toNat_natCast, Int.reduceToNat, List.length_replicate, run, $ran:ident, $bind:ident, List.length_append, size, List.length_take, List.length_drop]
  (repeat rw [if_pos (by omega)])
  rw [List.take_left' size, List.drop_zero]))

/-- Prove what the model of AppendInt returns, with the theorem `written` about the
AppendUint that it calls. -/
macro "appended_sign " model:ident written:ident : tactic => do
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let format := inModel `implementation
  `(tactic| (
  intro dst i h f hf
  unfold $format
  split
  · have e : (0 - BitVec.ofInt 64 i).toNat = i.natAbs := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofInt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]; omega
    rw [($written:ident _ _ (by omega) f hf), e, decimal_neg i (by omega), List.append_assoc]; rfl
  · have e : ((BitVec.ofInt 64 i).toNat : Int) = i := by rw [BitVec.toNat_ofInt]; omega
    rw [($written:ident _ _ (by omega) f hf), e]; rfl))

/-! ### Go 1.26 -/

/-- Whether a number has more than 29 bits, as Go computes it with 64-bit and
with 32-bit words. -/
abbrev more64 (n : BitVec 64) : Prop := ((n : BitVec 64) >>> (29 : Nat)) ≠ 0
abbrev more32 (n : BitVec 64) : Prop := ((((BitVec.ofNat 32 n.toNat) : BitVec 32) >>> (29 : Nat)) ||| (BitVec.ofNat 32 ((n : BitVec 64) >>> (32 : Nat)).toNat)) ≠ 0

theorem more64_iff (n : BitVec 64) : more64 n ↔ 536870912 ≤ n.toNat := by
  rw [more64, ne_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show ¬ n.toNat / 536870912 = 0 ↔ _
  omega
theorem more32_iff (n : BitVec 64) : more32 n ↔ 536870912 ≤ n.toNat := by
  have := n.isLt
  rw [more32, ne_eq, show (0 : BitVec 32) = 0#32 from rfl, BitVec.or_eq_zero_iff, BitVec.toNat_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show ¬ (n.toNat % 4294967296 / 536870912 = 0 ∧ n.toNat / 4294967296 % 4294967296 = 0) ↔ _
  omega

set_option linter.unusedVariables false in
/-- One pass of the loop that writes digits. -/
def goPairs (word : Nat) (more : BitVec 64 → Prop) [DecidablePred more] {S : Type} (table : List Nat) (text : Text) (next : Bool → Bool → BitVec 64 → Int → BitVec 32 → Int → Text → S) (done : Int → Text → S) (panic : S)
    (s0 s1 : Bool) (s2 : BitVec 64) (s3 : Int) (s4 : BitVec 32) (s5 : Int) (s6 : Text) : S :=
    (if s0 then (if s4 ≥ 100 then (if 0 ≤ (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt ∧ (BitVec.ofInt word (0 + (BitVec.ofInt word (s3
    - 2)).toInt)).toInt < (s6.length : Int) then (if 0 ≤ (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt ∧ (BitVec.ofInt word (1 +
    (BitVec.ofInt word (s3 - 2)).toInt)).toInt < ((s6.set (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8
    ((table[(BitVec.ofNat 8 (((s4 % 100) * 2) + 0).toNat).toNat]?).getD 0))).length : Int) then (next true false 0 (BitVec.ofInt word (s3 - 2)).toInt
    (s4 / 100) 0 ((s6.set (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) *
    2) + 0).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    (((s4 % 100) * 2) + 1).toNat).toNat]?).getD 0)))) else panic) else panic) else (if 0 ≤ (BitVec.ofNat word ((s4 * 2) + 1).toNat).toInt ∧
    (BitVec.ofNat word ((s4 * 2) + 1).toNat).toInt < (text.length : Int) then (if 0 ≤ (BitVec.ofInt word (s3 - 1)).toInt ∧ (BitVec.ofInt word (s3 -
    1)).toInt < (s6.length : Int) then (if s4 ≥ 10 then (if 0 ≤ (BitVec.ofNat word ((s4 * 2) + 0).toNat).toInt ∧ (BitVec.ofNat word ((s4 * 2) +
    0).toNat).toInt < (text.length : Int) then (if 0 ≤ (BitVec.ofInt word ((BitVec.ofInt word (s3 - 1)).toInt - 1)).toInt ∧ (BitVec.ofInt word
    ((BitVec.ofInt word (s3 - 1)).toInt - 1)).toInt < ((s6.set (BitVec.ofInt word (s3 - 1)).toInt.toNat ((text[(BitVec.ofNat word ((s4 * 2) +
    1).toNat).toInt.toNat]?).getD 0)).length : Int) then (done (BitVec.ofInt word ((BitVec.ofInt word (s3 - 1)).toInt - 1)).toInt ((s6.set (BitVec.ofInt
    word (s3 - 1)).toInt.toNat ((text[(BitVec.ofNat word ((s4 * 2) + 1).toNat).toInt.toNat]?).getD 0)).set (BitVec.ofInt word ((BitVec.ofInt word (s3 -
    1)).toInt - 1)).toInt.toNat ((text[(BitVec.ofNat word ((s4 * 2) + 0).toNat).toInt.toNat]?).getD 0))) else panic) else panic) else (done
    (BitVec.ofInt word (s3 - 1)).toInt (s6.set (BitVec.ofInt word (s3 - 1)).toInt.toNat ((text[(BitVec.ofNat word ((s4 * 2) + 1).toNat).toInt.toNat]?).getD
    0)))) else panic) else panic)) else (if s1 then (if 0 ≤ (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt ∧ (BitVec.ofInt word (0 +
    (BitVec.ofInt word (s3 - 2)).toInt)).toInt < (s6.length : Int) then (if 0 ≤ (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt ∧
    (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt < ((s6.set (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat
    (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) * 2) + 0).toNat).toNat]?).getD 0))).length : Int) then (if (BitVec.ofInt word (1 + s5)).toInt <
    4 then (next false true s2 (BitVec.ofInt word (s3 - 2)).toInt (s4 / 100) (BitVec.ofInt word (1 + s5)).toInt ((s6.set (BitVec.ofInt word (0 +
    (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) * 2) + 0).toNat).toNat]?).getD 0))).set
    (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) * 2) +
    1).toNat).toNat]?).getD 0)))) else (if 0 ≤ (BitVec.ofNat word (((s4 / 100) * 2) + 1).toNat).toInt ∧ (BitVec.ofNat word (((s4 / 100) * 2) +
    1).toNat).toInt < (text.length : Int) then (if 0 ≤ (BitVec.ofInt word ((BitVec.ofInt word (s3 - 2)).toInt - 1)).toInt ∧ (BitVec.ofInt word
    ((BitVec.ofInt word (s3 - 2)).toInt - 1)).toInt < (s6.length : Int) then (if s2 = 0 then (done (BitVec.ofInt word ((BitVec.ofInt word (s3 - 2)).toInt -
    1)).toInt (((s6.set (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) * 2)
    + 0).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    (((s4 % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word ((BitVec.ofInt word (s3 - 2)).toInt - 1)).toInt.toNat ((text[(BitVec.ofNat word
    (((s4 / 100) * 2) + 1).toNat).toInt.toNat]?).getD 0))) else (next false false s2 (BitVec.ofInt word ((BitVec.ofInt word (s3 - 2)).toInt - 1)).toInt 0
    0 (((s6.set (BitVec.ofInt word (0 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8 (((s4 % 100) * 2) +
    0).toNat).toNat]?).getD 0))).set (BitVec.ofInt word (1 + (BitVec.ofInt word (s3 - 2)).toInt)).toInt.toNat (BitVec.ofNat 8 ((table[(BitVec.ofNat 8
    (((s4 % 100) * 2) + 1).toNat).toNat]?).getD 0))).set (BitVec.ofInt word ((BitVec.ofInt word (s3 - 2)).toInt - 1)).toInt.toNat ((text[(BitVec.ofNat word
    (((s4 / 100) * 2) + 1).toNat).toInt.toNat]?).getD 0)))) else panic) else panic)) else panic) else panic) else (if more s2 then (next false true (s2 / 1000000000) s3 (BitVec.ofNat 32 (s2 % 1000000000).toNat) 0 s6) else (next true false 0 s3 (BitVec.ofNat 32
    s2.toNat) 0 s6))))

/-- The result of writing n in front of position i. -/
def Wrote {S : Type} (done : Int → Text → S) (r : S) (n i : Nat) (xs : List (BitVec 8)) : Prop :=
  ∃ (k : Nat) (ys : List (BitVec 8)), k + 1 ≤ i ∧ r = done ((i - (k + 1) : Nat) : Int) ys ∧ ys.length = xs.length ∧
    ys.drop (i - (k + 1)) = pad (k + 1) n ++ xs.drop i ∧ (k ≠ 0 → 10 ^ k ≤ n) ∧ n < 10 ^ (k + 1)

theorem Wrote.more {S : Type} {done : Int → Text → S} {r : S} {n i j : Nat} {xs ys : List (BitVec 8)} (h : Wrote done r (n / 10 ^ j) i ys) (some : n / 10 ^ j ≠ 0) (size : ys.length = xs.length)
    (e : ys.drop i = pad j n ++ xs.drop (i + j)) : Wrote done r n (i + j) xs := by
  obtain ⟨k, zs, h1, h2, h3, h4, h5, h6⟩ := h
  have p : 0 < 10 ^ j := Nat.pow_pos (by omega)
  refine ⟨k + j, zs, by omega, by rw [show i + j - (k + j + 1) = i - (k + 1) by omega]; exact h2, by omega, ?_, fun _ => ?_, ?_⟩
  · rw [show i + j - (k + j + 1) = i - (k + 1) by omega, h4, e, show k + j + 1 = (k + 1) + j by omega, pad_add (k + 1) j n, List.append_assoc]
  · rw [Nat.pow_add]
    refine (Nat.le_div_iff_mul_le p).mp ?_
    by_cases z : k = 0
    · subst z; exact Nat.pos_of_ne_zero some
    · exact h5 z
  · rw [show k + j + 1 = (k + 1) + j by omega, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul p).mp h6


section
variable {word : Nat} (hword : word = 32 ∨ word = 64) (more : BitVec 64 → Prop) [DecidablePred more] {S : Type} (next : Bool → Bool → BitVec 64 → Int → BitVec 32 → Int → Text → S) (done : Int → Text → S) (panic : S)
theorem pairLength : pairText.length = 200 := by decide +kernel
include hword
/-- Two digits of a number. -/
theorem pair_step (m : BitVec 32) (i : Nat) (xs : List (BitVec 8)) (hi : i + 2 ≤ 24) (hx : i + 2 ≤ xs.length) (hm : 100 ≤ m.toNat) :
    ∃ ys : List (BitVec 8), goPairs word more pairs pairText next done panic true false 0 ((i + 2 : Nat) : Int) m 0 xs = next true false 0 (i : Nat) (m / 100) 0 ys ∧ ys.length = xs.length ∧ ys.drop i = pad 2 m.toNat ++ xs.drop (i + 2) := by
  have w2 : (BitVec.ofInt word (((i + 2 : Nat) : Int) - 2)).toInt = ((i : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w1 : (BitVec.ofInt word (1 + ((i : Nat) : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w0 : (BitVec.ofInt word (0 + ((i : Nat) : Int))).toInt = ((i : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  unfold goPairs
  rw [if_pos rfl, if_pos (show m ≥ 100 from hm)]
  simp only [w2, w1, w0, List.length_set, Int.toNat_natCast]
  iterate 2 rw [if_pos (by omega)]
  refine ⟨_, rfl, by simp only [List.length_set], ?_⟩
  simp (discharger := first | omega | below) only [drop_two, plus_zero, tens, ones, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  refine ⟨?_, ?_⟩ <;> refine digit_eq _ _ ?_ ?_ <;> omega

theorem last_step (m : BitVec 32) (i : Nat) (xs : List (BitVec 8)) (hi : i ≤ 24) (hx : i ≤ xs.length) (hm : m.toNat < 100) (hn : m.toNat < 10 ^ i) (some : 0 < i) :
    Wrote done (goPairs word more pairs pairText next done panic true false 0 (i : Int) m 0 xs) m.toNat i xs := by
  have w1 : (BitVec.ofInt word ((i : Int) - 1)).toInt = ((i - 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  unfold goPairs
  rw [if_pos rfl, if_neg (show ¬ m ≥ 100 from Nat.not_le.mpr hm)]
  simp only [w1, plus_zero, double m hm, double_one m hm, int_at hword (m.toNat * 2) (by omega), int_at hword (m.toNat * 2 + 1) (by omega), Int.toNat_natCast, text_tens _ hm, text_ones _ hm, pairLength, List.length_set]
  iterate 2 rw [if_pos (by omega)]
  by_cases two : 10 ≤ m.toNat
  · have : 2 ≤ i := by
      rcases (by omega : i = 1 ∨ 2 ≤ i) with e | e
      · subst e; omega
      · exact e
    have w2 : (BitVec.ofInt word (((i - 1 : Nat) : Int) - 1)).toInt = ((i - 2 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
    simp only [w2, Int.toNat_natCast]
    rw [if_pos (show m ≥ 10 from two), if_pos (by omega), if_pos (by omega)]
    refine ⟨1, _, by omega, rfl, by simp only [List.length_set], ?_, fun _ => two, hm⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp (discharger := first | omega | (simp only [List.length_set]; omega)) only [Nat.add_sub_cancel, Nat.reduceAdd, show j + 2 - 1 = j + 1 by omega, drop_set, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true, true_and]
    refine digit_eq _ _ ?_ ?_ <;> omega
  · rw [if_neg (show ¬ m ≥ 10 from two)]
    refine ⟨0, _, by omega, rfl, by simp only [List.length_set], ?_, fun h => absurd rfl h, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp (discharger := first | omega | (simp only [List.length_set]; omega)) only [Nat.add_sub_cancel, Nat.zero_add, drop_set, pad, List.nil_append, List.cons_append]

/-- Two of the nine digits of a part. -/
theorem part_step (q : BitVec 64) (m : BitVec 32) (i c : Nat) (hc : c < 3) (xs : List (BitVec 8)) (hi : i + 2 ≤ 24) (hx : i + 2 ≤ xs.length) :
    ∃ ys : List (BitVec 8), goPairs word more pairs pairText next done panic false true q ((i + 2 : Nat) : Int) m (c : Int) xs = next false true q (i : Nat) (m / 100) ((c + 1 : Nat) : Int) ys ∧ ys.length = xs.length ∧ ys.drop i = pad 2 m.toNat ++ xs.drop (i + 2) := by
  have w2 : (BitVec.ofInt word (((i + 2 : Nat) : Int) - 2)).toInt = ((i : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w1 : (BitVec.ofInt word (1 + ((i : Nat) : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w0 : (BitVec.ofInt word (0 + ((i : Nat) : Int))).toInt = ((i : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have wc : (BitVec.ofInt word (1 + ((c : Nat) : Int))).toInt = ((c + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  unfold goPairs
  rw [if_neg Bool.false_ne_true, if_pos rfl]
  simp only [w2, w1, w0, wc, List.length_set, Int.toNat_natCast]
  iterate 3 rw [if_pos (by omega)]
  refine ⟨_, rfl, by simp only [List.length_set], ?_⟩
  simp (discharger := first | omega | below) only [drop_two, plus_zero, tens, ones, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  refine ⟨?_, ?_⟩ <;> refine digit_eq _ _ ?_ ?_ <;> omega

/-- The last three of the nine digits of a part. -/
theorem part_last (q : BitVec 64) (m : BitVec 32) (i : Nat) (xs : List (BitVec 8)) (hm : m.toNat < 1000) (hi : i + 3 ≤ 24) (hx : i + 3 ≤ xs.length) :
    ∃ ys : List (BitVec 8), goPairs word more pairs pairText next done panic false true q ((i + 3 : Nat) : Int) m 3 xs = (if q = 0 then done (i : Nat) ys else next false false q (i : Nat) 0 0 ys) ∧ ys.length = xs.length ∧ ys.drop i = pad 3 m.toNat ++ xs.drop (i + 3) := by
  have w2 : (BitVec.ofInt word (((i + 3 : Nat) : Int) - 2)).toInt = ((i + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w1 : (BitVec.ofInt word (1 + ((i + 1 : Nat) : Int))).toInt = ((i + 2 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w0 : (BitVec.ofInt word (0 + ((i + 1 : Nat) : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have w : (BitVec.ofInt word (((i + 1 : Nat) : Int) - 1)).toInt = ((i : Nat) : Int) := by rw [wrap hword _ (by omega)]; omega
  have hd : (m / 100).toNat = m.toNat / 100 := by rw [BitVec.toNat_udiv]; rfl
  have hd' : (m / 100).toNat < 100 := by omega
  unfold goPairs
  rw [if_neg Bool.false_ne_true, if_pos rfl]
  simp only [w2, w1, w0, w, List.length_set, Int.toNat_natCast, pairLength, double_one _ hd', int_at hword ((m / 100).toNat * 2 + 1) (by omega), text_ones _ hd']
  iterate 2 rw [if_pos (by omega)]
  rw [if_neg (by rw [wrap hword _ (by omega)]; omega)]
  iterate 2 rw [if_pos (by omega)]
  refine ⟨_, rfl, by simp only [List.length_set], ?_⟩
  rw [drop_set _ _ _ (by simp only [List.length_set]; omega)]
  simp (discharger := first | omega | below) only [drop_two, plus_zero, tens, ones, pad, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  simp only [BitVec.toNat_umod, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
  refine ⟨?_, ?_, ?_⟩ <;> refine digit_eq _ _ ?_ ?_ <;> omega

variable (run : Nat → Bool → Bool → BitVec 64 → Int → BitVec 32 → Int → Text → S)
  (goes : ∀ f b0 b1 n i m t xs c0 c1 q j l r ys, goPairs word more pairs pairText next done panic b0 b1 n i m t xs = next c0 c1 q j l r ys → run (f + 1) b0 b1 n i m t xs = run f c0 c1 q j l r ys)
  (ends : ∀ f b0 b1 n i m t xs j ys, goPairs word more pairs pairText next done panic b0 b1 n i m t xs = done j ys → run (f + 1) b0 b1 n i m t xs = done j ys)
include goes ends

theorem last_digits (f : Nat) (m : BitVec 32) (i : Nat) (xs : List (BitVec 8)) (hf : m.toNat < 100 ^ f) (hf' : 0 < f) (hi : i ≤ 24) (hx : i ≤ xs.length)
    (hm : m.toNat < 10 ^ i) (some : 0 < i) : Wrote done (run f true false 0 (i : Int) m 0 xs) m.toNat i xs := by
  induction f generalizing m i xs with
  | zero => omega
  | succ f ih =>
    by_cases small : m.toNat < 100
    · have w := last_step hword more next done panic m i xs hi hx small hm some
      obtain ⟨k, ys, h1, h2, h⟩ := id w
      rw [ends _ _ _ _ _ _ _ _ _ _ h2]; rw [h2] at w; exact w
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by
        rcases (by omega : i = 1 ∨ i = 2 ∨ 3 ≤ i) with e | e | e
        · subst e; omega
        · subst e; omega
        · omega⟩
      obtain ⟨ys, e, l, d⟩ := pair_step hword more next done panic m (j + 1) xs hi hx (by omega)
      have div : (m / 100).toNat = m.toNat / 100 := by rw [BitVec.toNat_udiv]; rfl
      have more : 0 < f := by
        rcases (by omega : f = 0 ∨ 0 < f) with e | e
        · subst e; omega
        · exact e
      have h := ih (m / 100) (j + 1) ys (by rw [div]; rw [Nat.pow_succ] at hf; omega) more (by omega) (by omega)
        (by rw [div]; rw [Nat.pow_add 10 (j + 1) 2] at hm; omega) (by omega)
      rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e]
      rw [div] at h
      exact Wrote.more (j := 2) (i := j + 1) h (by omega) l d

theorem part (q : BitVec 64) (f : Nat) (m : BitVec 32) (i : Nat) (xs : List (BitVec 8)) (hm : m.toNat < 1000000000) (hi : i + 9 ≤ 24) (hx : i + 9 ≤ xs.length) :
    ∃ ys : List (BitVec 8), run (f + 4) false true q ((i + 9 : Nat) : Int) m 0 xs = (if q = 0 then done (i : Nat) ys else run f false false q (i : Nat) 0 0 ys) ∧ ys.length = xs.length ∧ ys.drop i = pad 9 m.toNat ++ xs.drop (i + 9) := by
  have div (m : BitVec 32) : (m / 100).toNat = m.toNat / 100 := by rw [BitVec.toNat_udiv]; rfl
  obtain ⟨x1, e1, l1, d1⟩ := part_step hword more next done panic q m (i + 7) 0 (by omega) xs hi hx
  obtain ⟨x2, e2, l2, d2⟩ := part_step hword more next done panic q (m / 100) (i + 5) 1 (by omega) x1 (by omega) (by omega)
  obtain ⟨x3, e3, l3, d3⟩ := part_step hword more next done panic q (m / 100 / 100) (i + 3) 2 (by omega) x2 (by omega) (by omega)
  obtain ⟨x4, e4, l4, d4⟩ := part_last hword more next done panic q (m / 100 / 100 / 100) i x3 (by simp only [div]; omega) (by omega) (by omega)
  refine ⟨x4, ?_, by omega, ?_⟩
  · refine (goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e1).trans ((goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e2).trans ((goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e3).trans ?_))
    by_cases z : q = 0
    · rw [if_pos z] at e4 ⊢; exact ends _ _ _ _ _ _ _ _ _ _ e4
    · rw [if_neg z] at e4 ⊢; exact goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e4
  · rw [d4, d3, d2, d1]
    simp only [div]
    rw [pad_add 3 6 m.toNat, pad_add 2 4 m.toNat, pad_add 2 2 m.toNat]
    simp only [List.append_assoc, Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reducePow]

theorem whole (same : ∀ n, more n ↔ 536870912 ≤ n.toNat) (g f : Nat) (n : BitVec 64) (i : Nat) (xs : List (BitVec 8)) (hg : n.toNat < 10 ^ (9 * g)) (hf : 5 * g + 6 ≤ f) (hi : i ≤ 24) (hx : i ≤ xs.length)
    (hn : n.toNat < 10 ^ i) (some : 0 < n.toNat) (lo : BitVec 32) (c : Int) : Wrote done (run f false false n (i : Int) lo c xs) n.toNat i xs := by
  induction g generalizing n i xs f lo c with
  | zero => simp at hg; omega
  | succ g ih =>
    have pos : 0 < i := by
      rcases (by omega : i = 0 ∨ 0 < i) with e | e
      · subst e; omega
      · exact e
    by_cases small : n.toNat < 536870912
    · obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
      have e : goPairs word more pairs pairText next done panic false false n (i : Int) lo c xs = next true false 0 (i : Int) (BitVec.ofNat 32 n.toNat) 0 xs := by
        unfold goPairs
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg (by rw [same]; omega)]
      rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e]
      have same : (BitVec.ofNat 32 n.toNat).toNat = n.toNat := by rw [BitVec.toNat_ofNat]; omega
      have w := last_digits hword more next done panic run goes ends f (BitVec.ofNat 32 n.toNat) i xs ?_ (by omega) hi hx (by rw [same]; exact hn) pos
      · rw [same] at w; exact w
      rw [same]
      have : 100 ^ 6 ≤ 100 ^ f := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · obtain ⟨f, rfl⟩ : ∃ k, f = k + 5 := ⟨f - 5, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 9 := ⟨i - 9, by
        rcases (by omega : i ≤ 8 ∨ 9 ≤ i) with e | e
        · have : 10 ^ i ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) e
          omega
        · omega⟩
      have e : goPairs word more pairs pairText next done panic false false n ((j + 9 : Nat) : Int) lo c xs = next false true (n / 1000000000) ((j + 9 : Nat) : Int) (BitVec.ofNat 32 (n % 1000000000).toNat) 0 xs := by
        unfold goPairs
        rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_pos (by rw [same]; omega)]
      have hq : (n / 1000000000).toNat = n.toNat / 10 ^ 9 := by rw [BitVec.toNat_udiv]; rfl
      have hr : (BitVec.ofNat 32 (n % 1000000000).toNat).toNat = n.toNat % 10 ^ 9 := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_umod]
        show n.toNat % 1000000000 % 4294967296 = _
        omega
      obtain ⟨ys, r, l, d⟩ := part hword more next done panic run goes ends (n / 1000000000) f _ j xs (by rw [hr]; omega) hi hx
      rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e, r]
      rw [hr, pad_low] at d
      by_cases z : n / 1000000000 = 0
      · rw [if_pos z]
        have z' : n.toNat / 10 ^ 9 = 0 := by rw [← hq, z]; rfl
        exact ⟨8, ys, by omega, rfl, l, d, fun _ => by omega, by omega⟩
      · rw [if_neg z]
        have z' : (n / 1000000000).toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
        have h := ih f (n / 1000000000) j ys (by rw [hq]; rw [show 9 * (g + 1) = 9 * g + 9 by omega, Nat.pow_add] at hg; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)) (by omega) (by omega) (by omega)
          (by rw [hq]; rw [Nat.pow_add] at hn; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)) (by omega) 0 0
        rw [hq] at h z'
        exact h.more z' l d
end

/-- What the functions do that Go 1.26 calls to write a number. -/
def parts126 (word : Lean.TSyntax `num) (model : Lean.TSyntax `ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let more := if word.getNat == 32 then Lean.mkIdent ``more32 else Lean.mkIdent ``more64
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let limit := inModel `indexLimit
  let two := inModel `Callee0.implementation
  let step := inModel `Callee1.step
  let table := inModel `Callee1.byteTable0
  let text := inModel `Callee1.text0
  `(tactic| (
  have width : $limit = 2 ^ ($word - 1) := by decide
  have hword : $word = 32 ∨ $word = 64 := by decide
  have small : ∀ (i : Int) (h : 0 ≤ i ∧ i < 100), $two i = .done (decimal i) := by
    intro i h
    have : ∀ k : Fin 100, $two (k.val : Int) = .done (decimal (k.val : Int)) := by decide +kernel
    have := this ⟨i.toNat, by omega⟩
    rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
  have pass : ∀ (a : Text) (u : BitVec 64) (b0 b1 : Bool) (n : BitVec 64) (i : Int) (m : BitVec 32) (t : Int) (xs : Text), $step a u b0 b1 n i m t xs = goPairs $word $more pairs pairText .next .done .panic b0 b1 n i m t xs := by
    intro a u b0 b1 n i m t xs
    rw [← (by decide +kernel : $table = pairs), ← (by decide +kernel : $text = pairText)]; rfl))

/-- Prove what the model of FormatInt in Go 1.26 returns. An
int has `word` bits, and `model` is the namespace of the model. -/
macro "decimal_go126 " word:num model:ident : tactic => do
  let same := if word.getNat == 32 then Lean.mkIdent ``more32_iff else Lean.mkIdent ``more64_iff
  let parts ← parts126 word model
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let write := inModel `Callee1.implementation
  let loop := inModel `Callee1.run
  let ran := inModel `ran1
  let format := inModel `implementation
  let bind := Lean.mkIdent `Vergo.Run.bind
  `(tactic| (
  $parts:tactic
  intro i h f hf
  unfold $format
  by_cases tiny : 0 ≤ i ∧ i < 100
  · rw [if_pos tiny.1, if_pos tiny.2]
    try rw [wrap hword _ (by omega)]
    rw [small i tiny]; rfl
  have nat : ∃ u : BitVec 64, u.toNat = i.natAbs ∧ u = if i < 0 then 0 - BitVec.ofInt 64 i else BitVec.ofInt 64 i := by
    refine ⟨_, ?_, rfl⟩
    split
    · rw [BitVec.toNat_sub, BitVec.toNat_ofInt]; simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofInt]; omega
  obtain ⟨u, hu, e⟩ := nat
  have small : u.toNat < 9223372036854775809 := by omega
  obtain ⟨k, ys, hk, run, size, out, low, high⟩ := whole hword _ _ _ _ ($loop (List.replicate 24 0) u)
    (fun f b0 b1 n i m t xs c0 c1 q j l r ys h => by rw [$loop:ident, pass, h])
    (fun f b0 b1 n i m t xs j ys h => by rw [$loop:ident, pass, h]) $same 3 f u 24 (List.replicate 24 0) (by omega) (by omega) (by omega) (by simp) (by omega) (by omega) 0 0
  have run : $write (List.replicate 24 0) u f = .done ((23 - k : Nat) : Int) ys := by
    rw [show 23 - k = 24 - (k + 1) by omega]; exact run
  have size : ys.length = 24 := by rw [size]; rfl
  rw [show List.drop 24 (List.replicate 24 (0 : BitVec 8)) = [] from rfl, List.append_nil, show 24 - (k + 1) = 23 - k by omega] at out
  have hw : (BitVec.ofInt $word (((23 - k : Nat) : Int) - 1)).toInt = ((22 - k : Nat) : Int) ∨ k = 23 := by
    by_cases h : k = 23
    · exact .inr h
    · exact .inl (by rw [wrap hword _ (by omega)]; omega)
  have hw := hw.resolve_right (by
    intro h; subst h; have := low (by omega); omega)
  have hk : k ≤ 22 := by
    apply Classical.byContradiction; intro h
    have e : k = 23 := by omega
    subst e; have := low (by omega); omega
  have keep : List.take 24 (List.replicate 24 (0 : BitVec 8)) = List.replicate 24 0 := rfl
  have all := List.take_of_length_le (Nat.le_of_eq size)
  rw [decimal_pad k i (by rw [← hu]; exact low) (by rw [← hu]; exact high), ← hu]
  have some : 0 < 24 := by omega
  by_cases neg : i < 0
  · rw [if_neg (by omega)]
    simp only [neg, if_true] at e ⊢
    rw [← e]
    simp only [Int.toNat_natCast, Int.reduceToNat, List.length_replicate, keep, List.drop_zero, run, $ran:ident, $bind:ident, hw, List.length_set, size]
    (repeat rw [if_pos (by omega)])
    rw [List.take_of_length_le (by rw [List.length_set]; omega), drop_set _ _ _ (by omega), show 22 - k + 1 = 23 - k by omega, out]
  · rw [if_pos (by omega), if_neg (by omega)]
    simp only [neg, if_false] at e ⊢
    rw [← e]
    simp only [Int.toNat_natCast, Int.reduceToNat, List.length_replicate, keep, List.drop_zero, run, $ran:ident, $bind:ident, size, all, out]
    (repeat rw [if_pos (by omega)])))

/-- Prove that the model of AppendUint in Go 1.26 adds the digits to a text. -/
macro "appended_go126 " word:num model:ident : tactic => do
  let same := if word.getNat == 32 then Lean.mkIdent ``more32_iff else Lean.mkIdent ``more64_iff
  let parts ← parts126 word model
  let inModel (n : Lean.Name) := Lean.mkIdent (model.getId ++ n)
  let write := inModel `Callee1.implementation
  let loop := inModel `Callee1.run
  let ran := inModel `ran1
  let format := inModel `implementation
  let bind := Lean.mkIdent `Vergo.Run.bind
  `(tactic| (
  $parts:tactic
  intro dst u _ f hf
  unfold $format
  by_cases tiny : u.toNat < 100
  · rw [if_pos (BitVec.lt_def.mpr tiny), int_at hword _ (by omega), small _ (by omega)]; rfl
  obtain ⟨k, ys, hk, run, size, out, low, high⟩ := whole hword _ _ _ _ ($loop (List.replicate 24 0) u)
    (fun f b0 b1 n i m t xs c0 c1 q j l r ys h => by rw [$loop:ident, pass, h])
    (fun f b0 b1 n i m t xs j ys h => by rw [$loop:ident, pass, h]) $same 3 f u 24 (List.replicate 24 0) (by have := u.isLt; omega) (by omega) (by omega) (by simp) (by have := u.isLt; omega) (by omega) 0 0
  have run : $write (List.replicate 24 0) u f = .done ((23 - k : Nat) : Int) ys := by
    rw [show 23 - k = 24 - (k + 1) by omega]; exact run
  have size : ys.length = 24 := by rw [size]; rfl
  rw [show List.drop 24 (List.replicate 24 (0 : BitVec 8)) = [] from rfl, List.append_nil, show 24 - (k + 1) = 23 - k by omega] at out
  have hk : k ≤ 23 := by omega
  have keep : List.take 24 (List.replicate 24 (0 : BitVec 8)) = List.replicate 24 0 := rfl
  have all := List.take_of_length_le (Nat.le_of_eq size)
  have value : decimal (u.toNat : Int) = pad (k + 1) u.toNat := by
    rw [decimal_pad k u.toNat (by simpa using low) (by simpa using high), if_neg (by omega), Int.natAbs_natCast]
  rw [value, if_neg (mt BitVec.lt_def.mp tiny)]
  simp only [Int.toNat_natCast, Int.reduceToNat, List.length_replicate, keep, List.drop_zero, run, $ran:ident, $bind:ident, size, all, out]
  (repeat rw [if_pos (by omega)])))

end DecimalText
