import Contract
open Contract PaddedText

abbrev Text := List (BitVec 8)

-- A number that fits an int survives the round trip through a machine word.
theorem fits {w : Nat} (x : Int) (wide : 2 * Target.intLimit ≤ 2 ^ w)
    (low : -(Target.intLimit : Int) ≤ x) (high : x < Target.intLimit) : (BitVec.ofInt w x).toInt = x := by
  have wide' : (2 * (Target.intLimit : Int)) ≤ ((2 ^ w : Nat) : Int) := by exact_mod_cast wide
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

macro "fit" x:term : tactic => `(tactic| (
  rewrite [fits $x ?_ (by omega) (by omega)]
  rotate_left
  · decide))

theorem drop_set (xs : Text) (k : Nat) (c : BitVec 8) (inside : k < xs.length) :
    (xs.set k c).drop k = c :: xs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using inside)]
  simp [List.drop_set]

theorem digits_fuel (f g n : Nat) (rest : Text) (a : n < f) (b : n < g) : digits f n rest = digits g n rest := by
  induction f generalizing g n rest with
  | zero => omega
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
    rw [digits, digits]
    split
    · rfl
    · exact ih _ _ _ (by omega) (by omega)

/-! ### number writes the digits, then the zeros, then the sign -/

section
variable (g f : GoRecords.«fmt») (u : BitVec 64) (isSigned negative : Bool)
  (noPlus : f.«f_fmtFlags».«f_plus» = false) (noSpace : f.«f_fmtFlags».«f_space» = false)

/-- One digit, if there are more in front of it. -/
theorem step_digit (m : BitVec 64) (k : Nat) (xs : Text) (prec : Int) (large : 10 ≤ m.toNat)
    (inside : k < xs.length) (short : xs.length < Target.intLimit) :
    Callee0.Callee0.step g u isSigned false m (k + 1 : Nat) negative xs prec f =
      .next false (m / 10) k negative (xs.set k (BitVec.ofNat 8 (48 + m.toNat % 10))) prec f := by
  have digit : BitVec.ofNat 8 ((48 + m) - ((m / 10) * 10)).toNat = BitVec.ofNat 8 (48 + m.toNat % 10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod]
    have := m.isLt
    omega
  unfold Callee0.Callee0.step
  rw [if_neg (by simp), if_pos (show m ≥ 10 from by rw [ge_iff_le, BitVec.le_def]; simpa using large)]
  fit (((k + 1 : Nat) : Int) - 1)
  rw [show ((k + 1 : Nat) : Int) - 1 = k by omega, if_pos (by omega), if_pos (by omega), digit]
  rfl

theorem step_first (m : BitVec 64) (k : Nat) (xs : Text) (prec : Int) (small : m.toNat < 10)
    (inside : k < xs.length) (short : xs.length < Target.intLimit) :
    Callee0.Callee0.step g u isSigned false m (k + 1 : Nat) negative xs prec f =
      .next true 0 k negative (xs.set k (BitVec.ofNat 8 (48 + m.toNat))) prec f := by
  obtain ⟨d, rfl, digit⟩ : ∃ d : Nat, m = BitVec.ofNat 64 d ∧ d < 10 := ⟨m.toNat, by simp, small⟩
  have value : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; omega
  unfold Callee0.Callee0.step
  rw [if_neg (by simp), if_neg (show ¬ (BitVec.ofNat 64 d ≥ 10) from by rw [ge_iff_le, BitVec.le_def, value]; simp; omega)]
  fit (((k + 1 : Nat) : Int) - 1)
  rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [if_pos (by decide), if_pos (by omega), if_pos (by omega)]
    rfl

theorem run_digits (d : Nat) (m : BitVec 64) (k : Nat) (xs : Text) (prec : Int) (bound : m.toNat < 10 ^ d)
    (room : d ≤ k) (some : 0 < d) (inside : k ≤ xs.length) (short : xs.length < Target.intLimit) :
    ∃ c k' xs', c ≤ d ∧ k ≤ k' + d ∧ k' < k ∧ xs'.length = xs.length ∧ xs'.drop k' = digits (m.toNat + 1) m.toNat (xs.drop k) ∧
      ∀ fuel, Callee0.Callee0.run g u isSigned (fuel + c) false m k negative xs prec f =
        Callee0.Callee0.run g u isSigned fuel true 0 (k' : Nat) negative xs' prec f := by
  induction d generalizing m k xs with
  | zero => omega
  | succ d ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases small : m.toNat < 10
    · refine ⟨1, k, xs.set k (BitVec.ofNat 8 (48 + m.toNat)), by omega, by omega, by omega, by rw [List.length_set], ?_, fun fuel => ?_⟩
      · rw [digits, if_pos small, drop_set _ _ _ (by omega)]
      · rw [Callee0.Callee0.run, step_first g f u isSigned negative m k xs prec small (by omega) short]
    · have quotient : (m / 10).toNat = m.toNat / 10 := by rw [BitVec.toNat_udiv]; rfl
      have more : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp at bound; omega
        · exact h
      obtain ⟨c, k', xs', a, b, b', l, t, r⟩ := ih (m / 10) k (xs.set k (BitVec.ofNat 8 (48 + m.toNat % 10)))
        (by rw [quotient]; rw [Nat.pow_succ] at bound; omega) (by omega) more (by rw [List.length_set]; omega) (by rw [List.length_set]; exact short)
      refine ⟨c + 1, k', xs', by omega, by omega, by omega, by rw [l, List.length_set], ?_, fun fuel => ?_⟩
      · rw [t, quotient, drop_set _ _ _ (by omega), digits.eq_def (m.toNat + 1), ]
        dsimp only
        rw [if_neg small]
        exact digits_fuel _ _ _ _ (by omega) (by omega)
      · rw [← Nat.add_assoc, Callee0.Callee0.run, step_digit g f u isSigned negative m k xs prec (by omega) (by omega) short]
        exact r fuel

/-- The sign goes in front. -/
theorem step_sign (k : Nat) (xs : Text) (prec : Int) (z : BitVec 64) (enough : prec ≤ (xs.length : Int) - k)
    (room : 0 < k) (inside : k ≤ xs.length) (short : xs.length < Target.intLimit) (noPlus : f.«f_fmtFlags».«f_plus» = false) (noSpace : f.«f_fmtFlags».«f_space» = false) :
    Callee0.Callee0.step g u isSigned true z k negative xs prec f =
      .done (if negative then 45 :: xs.drop k else xs.drop k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold Callee0.Callee0.step
  rw [if_pos rfl, if_pos (by omega)]
  fit ((xs.length : Int) - (k + 1 : Nat))
  rw [if_neg (by omega)]
  fit (((k + 1 : Nat) : Int) - 1)
  rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
  cases negative
  · simp only [noPlus, noSpace, Bool.false_eq_true, if_false]
    rw [if_pos (by omega)]
    simp
  · simp only [if_true, List.length_set]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [Int.toNat_natCast]
    rw [List.take_of_length_le (by simp), drop_set _ _ _ (by omega)]

theorem run_zeros (z : Nat) (k : Nat) (xs : Text) (prec : Int) (count : (z : Int) = max 0 (prec - (xs.length - k)))
    (room : z < k) (inside : k ≤ xs.length) (short : xs.length < Target.intLimit) (noPlus : f.«f_fmtFlags».«f_plus» = false) (noSpace : f.«f_fmtFlags».«f_space» = false) (fuel : Nat) :
    Callee0.Callee0.run g u isSigned (fuel + z + 1) true 0 k negative xs prec f =
      .done (if negative then 45 :: (List.replicate z 48 ++ xs.drop k) else List.replicate z 48 ++ xs.drop k) := by
  induction z generalizing k xs with
  | zero =>
    rw [Callee0.Callee0.run, step_sign g f u isSigned negative k xs prec 0 (by omega) (by omega) inside short noPlus noSpace]
    rfl
  | succ z ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have one : Callee0.Callee0.step g u isSigned true 0 (k + 1 : Nat) negative xs prec f =
        .next true 0 k negative (xs.set k 48) prec f := by
      unfold Callee0.Callee0.step
      rw [if_pos rfl, if_pos (by omega)]
      fit ((xs.length : Int) - (k + 1 : Nat))
      rw [if_pos (by omega)]
      fit (((k + 1 : Nat) : Int) - 1)
      rw [show ((k + 1 : Nat) : Int) - 1 = k by omega, if_pos (by omega), if_pos (by omega)]
      rfl
    rw [Callee0.Callee0.run, one]
    dsimp only
    rw [show fuel + (z + 1) = fuel + z + 1 by omega,
      ih k (xs.set k 48) (by rw [List.length_set]; omega) (by omega) (by rw [List.length_set]; omega) (by rw [List.length_set]; exact short),
      drop_set _ _ _ (by omega), List.replicate_succ', List.append_assoc]
    rfl
end

/-! ### The padding -/

theorem count_ascii (p : Text) (ascii : ∀ c ∈ p, c.toNat < 128) (short : p.length < Target.intLimit) (budget : Nat)
    (left i : Nat) (all : i + left = p.length) (fuel : Nat) (enough : left < fuel) :
    Callee0.Callee1.Callee0.run p budget fuel i p.length = .done p.length := by
  induction left generalizing i fuel with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [Callee0.Callee1.Callee0.run, Callee0.Callee1.Callee0.step, if_neg (by omega), show i = p.length by omega]
  | succ left ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have low : ¬ ((p[(i : Int).toNat]?).getD 0 ≥ 128) := by
      rw [Int.toNat_natCast, List.getElem?_eq_getElem (by omega), Option.getD_some, ge_iff_le, BitVec.le_def]
      have := ascii _ (List.getElem_mem (show i < p.length by omega))
      simp; omega
    have one : Callee0.Callee1.Callee0.step p budget i p.length = .next ((i + 1 : Nat) : Int) p.length := by
      rw [Callee0.Callee1.Callee0.step, if_pos (by omega), if_pos (by omega), if_neg low]
      fit (1 + (i : Int))
      rw [show 1 + (i : Int) = ((i + 1 : Nat) : Int) by omega]
    rw [Callee0.Callee1.Callee0.run, one]
    exact ih (i + 1) (by omega) fuel (by omega)

theorem count (p : Text) (ascii : ∀ c ∈ p, c.toNat < 128) (short : p.length < Target.intLimit) (fuel : Nat) (enough : p.length < fuel) :
    Callee0.Callee1.Callee0.implementation p fuel = .done p.length := by
  unfold Callee0.Callee1.Callee0.implementation Callee0.Callee1.Callee0.entry
  exact count_ascii p ascii short fuel p.length 0 (by omega) fuel enough

theorem fill (f0 f : GoRecords.«fmt») (n0 : Int) (n : Nat) (c : BitVec 8) (short : n < Target.intLimit) (left i : Nat) (all : i + left = n)
    (xs : Text) (size : xs.length = n) (done : xs.take i = List.replicate i c) (fuel : Nat) (enough : left < fuel) :
    Callee0.Callee1.Callee1.run f0 n0 fuel ((i : Int) - 1) c xs n f =
      .done ⟨f.«f_buf» ++ List.replicate n c, f.«f_fmtFlags», f.«f_wid»⟩ := by
  induction left generalizing i xs fuel with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [Callee0.Callee1.Callee1.run, Callee0.Callee1.Callee1.step]
    fit (1 + ((i : Int) - 1))
    rw [if_neg (by omega)]
    rw [show n = i by omega, ← done, List.take_of_length_le (by omega)]
  | succ left ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have one : Callee0.Callee1.Callee1.step f0 n0 ((i : Int) - 1) c xs n f = .next (((i + 1 : Nat) : Int) - 1) c (xs.set i c) n f := by
      rw [Callee0.Callee1.Callee1.step]
      fit (1 + ((i : Int) - 1))
      rw [show 1 + ((i : Int) - 1) = i by omega, if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show ((i + 1 : Nat) : Int) - 1 = i by omega]
      rfl
    rw [Callee0.Callee1.Callee1.run, one]
    refine ih (i + 1) (by omega) (xs.set i c) (by rw [List.length_set]; exact size) ?_ fuel (by omega)
    rw [List.take_succ, List.take_set_of_le (by omega), done, List.getElem?_set_self (by omega), List.replicate_succ']
    rfl

/-- pad runs after fmtInteger has turned the flag for zeros off, so it uses spaces. -/
theorem spaces (f : GoRecords.«fmt») (n : Int) (noZero : f.«f_fmtFlags».«f_zero» = false) (short : n < Target.intLimit) (fuel : Nat) (enough : n.toNat < fuel) :
    Callee0.Callee1.Callee1.implementation f n fuel = .done ⟨f.«f_buf» ++ List.replicate n.toNat 32, f.«f_fmtFlags», f.«f_wid»⟩ := by
  unfold Callee0.Callee1.Callee1.implementation Callee0.Callee1.Callee1.entry
  by_cases none : n ≤ 0
  · rw [if_pos none, show n.toNat = 0 by omega]; simp
  · rw [if_neg none, noZero, if_neg (by simp), if_pos (by omega)]
    simp only [List.length_replicate]
    exact fill f f n n.toNat 32 (by omega) n.toNat 0 (by omega) _ (by simp) (by simp) fuel enough

theorem padded (f : GoRecords.«fmt») (b : Text) (noZero : f.«f_fmtFlags».«f_zero» = false) (ascii : ∀ c ∈ b, c.toNat < 128)
    (short : b.length < Target.intLimit) (low : 0 ≤ f.«f_wid») (high : f.«f_wid» < Target.intLimit) (fuel : Nat) (enough : b.length + f.«f_wid».toNat < fuel) :
    let gap := (if f.«f_fmtFlags».«f_widPresent» then f.«f_wid».toNat else 0) - b.length
    Callee0.Callee1.implementation f b fuel =
      .done ⟨f.«f_buf» ++ (if f.«f_fmtFlags».«f_minus» then b ++ List.replicate gap 32 else List.replicate gap 32 ++ b), f.«f_fmtFlags», f.«f_wid»⟩ := by
  intro gap
  unfold Callee0.Callee1.implementation
  cases present : f.«f_fmtFlags».«f_widPresent»
  · simp [gap, present]
  · by_cases zero : f.«f_wid» = 0
    · simp [gap, present, zero]
    · have size : gap = (f.«f_wid» - b.length).toNat := by simp only [gap, present, if_true]; omega
      rw [if_pos rfl, if_neg zero, count b ascii short fuel (by omega)]
      simp only [Callee0.Callee1.ran0, Vergo.Run.bind]
      fit (f.«f_wid» - b.length)
      cases minus : f.«f_fmtFlags».«f_minus»
      · rw [if_neg (by simp), spaces f _ noZero (by omega) fuel (by omega)]
        simp only [Callee0.Callee1.ran1, ← size]
        simp
      · rw [if_pos rfl, spaces ⟨f.«f_buf» ++ b, f.«f_fmtFlags», f.«f_wid»⟩ _ noZero (by omega) fuel (by omega)]
        simp only [Callee0.Callee1.ran1, ← size]
        simp

/-! ### All together -/

theorem negated (u : BitVec 64) (negative : u.toInt < 0) : (0 - u).toNat = u.toInt.natAbs := by
  have := u.isLt
  rw [BitVec.toInt_eq_toNat_cond] at negative ⊢
  rw [BitVec.toNat_sub]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
  split at negative <;> split <;> omega

theorem entry_state (old : Text) (u : BitVec 64) (isSigned zero minus widPresent : Bool) (wid : Int) (low : 0 ≤ wid) (high : wid ≤ 1000000)
    (room : 1000100 < Target.intLimit) :
    let n : Int := if isSigned then u.toInt else u.toNat
    let size : Nat := if widPresent then max 68 (3 + wid.toNat) else 68
    let f : GoRecords.«fmt» := ⟨old, ⟨widPresent, minus, false, false, zero⟩, wid⟩
    ∃ m : BitVec 64, m.toNat = n.natAbs ∧
    Callee0.Callee0.entry f u isSigned = .next false m size (decide (n < 0)) (List.replicate size 0)
      (if zero && !minus && widPresent then (if n < 0 then wid - 1 else wid) else 0) f := by
  intro n size f
  have same : (BitVec.ofNat 64 u.toNat).toInt = u.toInt := by simp
  refine ⟨if n < 0 then 0 - u else u, ?_, ?_⟩
  · split
    · next negative =>
      cases isSigned
      · simp [n] at negative; omega
      · exact negated u negative
    · next positive =>
      cases isSigned
      · simp [n]
      · simp only [n, if_true] at positive ⊢
        rw [BitVec.toInt_eq_toNat_cond] at positive ⊢
        have := u.isLt
        split at positive <;> split <;> omega
  · unfold Callee0.Callee0.entry
    have w3 : (3 + wid).toNat = 3 + wid.toNat := by omega
    dsimp only [f]
    fit (3 + wid)
    fit (wid - 1)
    have big : (0 : Int) ≤ 3 + wid := by omega
    have back : ((wid.toNat : Nat) : Int) = wid := by omega
    have most : max 68 (3 + wid.toNat) = if 3 + wid > 68 then 3 + wid.toNat else 68 := by split <;> omega
    cases isSigned
    · have positive : ¬ (n < 0) := by simp only [n]; simp
      cases zero <;> cases minus <;> cases widPresent <;> by_cases large : 3 + wid > 68 <;>
        simp [positive, size, most, back, large, w3, big]
    · by_cases negative : u.toInt < 0 <;>
      cases zero <;> cases minus <;> cases widPresent <;> by_cases large : 3 + wid > 68 <;>
        simp [n, negative, size, most, back, large, w3, big]

theorem digit_count (d n : Nat) (rest : Text) (bound : n < 10 ^ d) (some : 0 < d) (fuel : Nat) (enough : n < fuel) :
    (digits fuel n rest).length ≤ d + rest.length := by
  induction d generalizing n rest fuel with
  | zero => omega
  | succ d ih =>
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [digits]
    split
    · simp; omega
    · have more : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp at bound; omega
        · exact h
      have := ih (n / 10) (BitVec.ofNat 8 (48 + n % 10) :: rest) (by rw [Nat.pow_succ] at bound; omega) more fuel (by omega)
      simp at this; omega

/-- What number returns: the decimal text, with zeros up to the width if the flags ask for them. -/
theorem numbered (old : Text) (u : BitVec 64) (isSigned zero minus widPresent : Bool) (wid : Int) (low : 0 ≤ wid) (high : wid ≤ 1000000)
    (room : 1000100 < Target.intLimit) (fuel : Nat) (enough : 1000100 ≤ fuel) :
    let n : Int := if isSigned then u.toInt else u.toNat
    Callee0.Callee0.implementation ⟨old, ⟨widPresent, minus, false, false, zero⟩, wid⟩ u isSigned fuel =
      .done (zeroPadded (if zero && !minus && widPresent then wid.toNat else 0) n) := by
  intro n
  obtain ⟨m, abs, start⟩ := entry_state old u isSigned zero minus widPresent wid low high room
  replace abs : m.toNat = n.natAbs := abs
  have few : m.toNat < 10 ^ 20 := by have := m.isLt; omega
  revert start
  generalize sized : (if widPresent then max 68 (3 + wid.toNat) else 68) = size
  generalize precise : (if zero && !minus && widPresent then (if n < 0 then wid - 1 else wid) else 0 : Int) = prec
  intro start
  have big : 68 ≤ size ∧ size ≤ 1000003 := by split at sized <;> omega
  have fitting : prec + 3 ≤ size ∧ -1 ≤ prec := by
    cases widPresent
    · simp at sized precise; omega
    · simp only [if_true] at sized
      split at precise
      · split at precise <;> omega
      · omega
  obtain ⟨c, k, xs, a, b, b', l, t, r⟩ := run_digits ⟨old, ⟨widPresent, minus, false, false, zero⟩, wid⟩ ⟨old, ⟨widPresent, minus, false, false, zero⟩, wid⟩
    u isSigned (decide (n < 0)) 20 m size (List.replicate size 0) prec few (by omega) (by omega) (by simp) (by simp; omega)
  rw [List.length_replicate] at l
  rw [show (List.replicate size (0 : BitVec 8)).drop size = [] by simp] at t
  have count : (digits (m.toNat + 1) m.toNat []).length = size - k := by rw [← t, List.length_drop, l]
  generalize zeros : (max 0 (prec - (xs.length - k)) : Int).toNat = z
  have zerosAre : (z : Int) = max 0 (prec - (xs.length - k)) := by omega
  unfold Callee0.Callee0.implementation
  rw [show Callee0.Callee0.entry _ _ _ = _ from start]
  dsimp only
  rw [show fuel = (fuel - c - z - 1 + z + 1) + c by omega, r,
    run_zeros _ _ _ _ _ z k xs prec zerosAre (by omega) (by omega) (by omega) rfl rfl, t]
  congr 1
  have text : decimal n = if n < 0 then 45 :: digits (m.toNat + 1) m.toNat [] else digits (m.toNat + 1) m.toNat [] := by rw [decimal, abs]
  have length : (decimal n).length = (if n < 0 then 1 else 0) + (size - k) := by
    rw [text]; split <;> simp only [List.length_cons, count] <;> omega
  have same : z = (if zero && !minus && widPresent then wid.toNat else 0) - (decimal n).length := by
    rw [length]
    split at precise
    · next on =>
      rw [if_pos on]
      split at precise <;> next sign => simp only [sign, if_true, if_false]; omega
    · next off => rw [if_neg off]; omega
  rw [zeroPadded, ← same]
  by_cases negative : n < 0
  · simp [negative, abs]
  · simp [negative, text]

theorem zeroPadded_ascii (width : Nat) (n : Int) : ∀ c ∈ zeroPadded width n, c.toNat < 128 := by
  obtain ⟨front, same, some, value, each⟩ := digits_spec (n.natAbs + 1) n.natAbs [] (by omega)
  rw [List.append_nil] at same
  intro c found
  have digit (inside : c ∈ front) : c.toNat < 128 := by have := each c inside; omega
  have zero (k : Nat) (inside : c ∈ List.replicate k 48) : c.toNat < 128 := by rw [(List.mem_replicate.mp inside).2]; decide
  unfold zeroPadded at found
  split at found
  · rcases List.mem_cons.mp found with sign | rest
    · rw [sign]; decide
    · rcases List.mem_append.mp rest with a | a
      · exact zero _ a
      · exact digit (same ▸ a)
  · next positive =>
    rcases List.mem_append.mp found with a | a
    · exact zero _ a
    · rw [decimal, if_neg positive, same] at a; exact digit a

theorem zeroPadded_zero (n : Int) : zeroPadded 0 n = decimal n := by
  unfold zeroPadded decimal
  split <;> simp

theorem proved : Contract := by
  intro old u isSigned zero minus widPresent wid low high short
  refine ⟨2000200, fun fuel enough => ?_⟩
  intro n width
  have few : (decimal n).length ≤ 21 := by
    have small : n.natAbs < 10 ^ 20 := by
      have := u.isLt
      cases isSigned
      · simp only [n]; simp; omega
      · simp only [n, if_true]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have := digit_count 20 n.natAbs [] small (by omega) (n.natAbs + 1) (by omega)
    rw [decimal]; split <;> simp at this ⊢ <;> omega
  unfold implementation Callee0.implementation
  rw [numbered old u isSigned zero minus widPresent wid low high (by omega) fuel (by omega)]
  simp only [Callee0.ran0, Vergo.Run.bind]
  generalize shown : zeroPadded _ _ = b
  have length : b.length = max (if zero && !minus && widPresent then wid.toNat else 0) (decimal n).length := by
    rw [← shown, zeroPadded_length]
  have least : b.length ≤ 1000021 := by rw [length]; split <;> omega
  rw [padded _ b rfl (by rw [← shown]; exact zeroPadded_ascii _ _) (by omega) low (by dsimp only; omega) fuel (by dsimp only; omega)]
  simp only [Callee0.ran1, ran0]
  congr 2
  rw [show (if widPresent = true then wid.toNat else 0) = width from rfl]
  cases minus
  · cases zero
    · simp only [Bool.false_and, Bool.false_eq_true, if_false, zeroPadded_zero] at shown ⊢
      rw [← shown]; rfl
    · have wide : (if (true && !false && widPresent) = true then wid.toNat else 0) = width := by simp [width]
      rw [wide] at shown length
      simp only [Bool.false_eq_true, if_false, if_true]
      rw [show width - b.length = 0 by omega, ← shown]; rfl
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, zeroPadded_zero, if_true] at shown ⊢
    rw [← shown]; rfl
