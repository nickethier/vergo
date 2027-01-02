import RuleLoop

/-! Rules with loops for which it is enough to know how numbers compare before
every pass. This library runs the model on examples and guesses facts such as
`i + 1 ≤ xs.length`, some of them only for one value of a flag. It then proves
those that it needs: that they are true at the start and stay true in each pass.
There is one small proof for each way through a pass, so a loop with many
branches needs no large proof. A fact that turns out to be wrong is left out, or
a weaker one takes its place.

Calls of other loops get a theorem of their own, with what the caller knows about
the arguments and what it needs from the results. Two loops that do the same
number of passes are one loop with the variables of both.

The guesses and the examples only help to find a proof. Lean checks all of it. -/

namespace RuleInside
open Lean Meta Elab Tactic RuleLoop RuleArithmetic

/-! ### What a proof consists of -/

/-- The numbers in `ms` say that `t` comes before `s`: the first one that changes gets smaller. -/
def Smaller {S : Type} : List (S → Nat) → S → S → Prop
  | [], _, _ => False
  | m :: ms, t, s => m t ≤ m s ∧ (m t < m s ∨ Smaller ms t s)

theorem Smaller.wf {S : Type} : ∀ ms : List (S → Nat), ∀ s, Acc (Smaller ms) s
  | [], s => ⟨s, fun _ h => h.elim⟩
  | m :: ms, s => by
    suffices ∀ n s, m s < n → Acc (Smaller (m :: ms)) s from this _ s (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro s h; omega
    | succ n ih =>
      intro s hs
      have inner := Smaller.wf ms s
      induction inner with
      | intro s _ again =>
        refine ⟨s, fun t ⟨le, h⟩ => ?_⟩
        by_cases small : m t < m s
        · exact ih t (by omega)
        · exact again t (h.resolve_left small) (by omega)

/-- With enough fuel, `x` gives a value with `P`. -/
def Goal {α : Type} (P : α → Prop) (x : Nat → α) : Prop := ∃ v, Ends x v ∧ P v

theorem Goal.now {α : Type} {P : α → Prop} {v : α} (h : P v) : Goal P (fun _ => v) := ⟨v, Ends.const v, h⟩

theorem Goal.call {α β : Type} {P : β → Prop} {a : Nat → α} {v : α} (C : α → Nat → β)
    (h : Ends a v) (k : Goal P (fun f => C v f)) : Goal P (fun f => C (a f) f) := by
  obtain ⟨w, hw, p⟩ := k
  exact ⟨w, Ends.step C h hw, p⟩

theorem Goal.swap {α β : Type} {P : β → Prop} {a b : Nat → α} (C : α → Nat → β)
    (h : ∀ f, a f = b f) (k : Goal P (fun f => C (b f) f)) : Goal P (fun f => C (a f) f) := by
  obtain ⟨w, hw, p⟩ := k
  exact ⟨w, Ends.swap C h hw, p⟩

/-- The value is that of a function that ended, and `Q` holds for its result. -/
def Result {V R : Type} (done : R → V) (Q : R → Prop) (v : V) : Prop := ∃ r, v = done r ∧ Q r

/-- What one pass does: it goes on with `I`, or it ends. -/
inductive After {V S R : Type} (next : S → V) (done : R → V) (I : S → Prop) (Q : R → Prop) (ms : List (S → Nat)) (s : S) (v : V) : Prop
  | next (t : S) (e : v = next t) (h : I t) (d : Smaller ms t s)
  | done (r : R) (e : v = done r) (q : Q r)

theorem loop {V S R : Type} (step : Nat → S → V) (run : Nat → Nat → S → V) (next : S → V) (done : R → V)
    (I : S → Prop) (Q : R → Prop) (ms : List (S → Nat))
    (onNext : ∀ b k s t, step b s = next t → run b (k + 1) s = run b k t)
    (onDone : ∀ b k s r, step b s = done r → run b (k + 1) s = done r)
    (pass : ∀ s, I s → Goal (After next done I Q ms s) (fun f => step f s)) (s : S) (h : I s) :
    Goal (Result done Q) (fun f => run f f s) := by
  suffices ∃ r, Q r ∧ ∃ n, ∀ b k, n ≤ b → n ≤ k → run b k s = done r by
    obtain ⟨r, q, n, hn⟩ := this
    exact ⟨done r, ⟨n, fun f hf => hn f f hf hf⟩, r, rfl, q⟩
  induction Smaller.wf ms s with
  | intro s _ ih =>
    obtain ⟨v, ⟨n, hn⟩, a⟩ := pass s h
    cases a with
    | next t e i d =>
      obtain ⟨r, q, m, hm⟩ := ih t d i
      refine ⟨r, q, max n m + 1, fun b k hb hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
      rw [onNext b k s t ((hn b (by omega)).trans e)]
      exact hm b k (by omega) (by omega)
    | done r e q =>
      refine ⟨r, q, n + 1, fun b k hb hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
      exact onDone b k s r ((hn b (by omega)).trans e)

theorem Goal.ends {V R : Type} {done : R → V} {Q : R → Prop} {x : Nat → V} (h : Goal (Result done Q) x) :
    ∃ r, Ends x (done r) ∧ Q r := by
  obtain ⟨v, e, r, rfl, q⟩ := h
  exact ⟨r, e, q⟩

theorem start {V : Type} {x : Nat → V} {y : V} (h : Goal (· = y) x) : ∃ f, x f = y := by
  obtain ⟨v, ⟨n, hn⟩, rfl⟩ := h
  exact ⟨n, hn n (Nat.le_refl n)⟩

theorem Ends.both {α β : Type} {x : Nat → α} {y : Nat → β} {a : α} {b : β} (h : Ends x a) (k : Ends y b) :
    Ends (fun f => (x f, y f)) (a, b) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨max n m, fun f hf => by simp only [hn f (by omega), hm f (by omega)]⟩

/-- What a theorem says about some results of two calls is true for their results. -/
theorem about {V R : Type} {x : Nat → V} {done : R → V} {Q : R → Prop} (of : V → List R) (back : ∀ r, of (done r) = [r])
    {r : R} (h : Ends x (done r)) (k : ∃ r, Ends x (done r) ∧ Q r) : Q r := by
  obtain ⟨r', e, q⟩ := k
  have := congrArg of (h.unique e)
  rw [back, back] at this
  cases this; exact q

/-! ### Numbers -/

theorem wrap (w : Nat) (m : Int) (hm : ((2 ^ (w - 1) : Nat) : Int) = m) (hw : 0 < w) (x : Int) (h : -m ≤ x ∧ x < m) : (BitVec.ofInt w x).toInt = x := by
  subst hm
  have := h.1; have := h.2
  exact toInt_wrap w x hw (by simpa using h.1) (by simpa using h.2)
theorem wrap64 (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x :=
  wrap 64 9223372036854775808 (by decide) (by decide) x h
theorem wrap32 (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt 32 x).toInt = x :=
  wrap 32 2147483648 (by decide) (by decide) x h
theorem nat64 (n : Nat) (h : n < 9223372036854775808) : (BitVec.ofNat 64 n).toInt = (n : Int) := by
  rw [toInt_nat, wrap64 _ (by omega)]
theorem again64 (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt
theorem eq_nat {w : Nat} (x y : BitVec w) : (x = y) = (x.toNat = y.toNat) := propext BitVec.toNat_eq
theorem lt_nat {w : Nat} (x y : BitVec w) : (x < y) = (x.toNat < y.toNat) := propext BitVec.lt_def
theorem le_nat {w : Nat} (x y : BitVec w) : (x ≤ y) = (x.toNat ≤ y.toNat) := propext BitVec.le_def

theorem range64 (x : BitVec 64) : -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 := by
  have := BitVec.toInt_lt (x := x); have := BitVec.le_toInt (x := x)
  simp at *; omega
theorem bits_range (x : BitVec 64) (k : Nat) (m : Int) (hk : k < 64) (hm : ((2 ^ k : Nat) : Int) = m) (h : x.toNat < 2 ^ k) : 0 ≤ x.toInt ∧ x.toInt < m := by
  have h2 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  have : x.toInt = (x.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  omega
theorem bits_of {w : Nat} (b : BitVec w) (h : w ≤ 64) : (BitVec.ofNat 64 b.toNat).toNat < 2 ^ w := by
  have := b.isLt
  have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) h
  rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) b.isLt
theorem bits_and (x y : BitVec 64) (k : Nat) (h : y.toNat < 2 ^ k) : (x &&& y).toNat < 2 ^ k := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right h
theorem bits_and' (x y : BitVec 64) (k : Nat) (h : x.toNat < 2 ^ k) : (x &&& y).toNat < 2 ^ k := by
  rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left h
theorem bits_more (x : BitVec 64) {k n : Nat} (h : x.toNat < 2 ^ k) (e : k ≤ n) : x.toNat < 2 ^ n :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) e)
theorem bits_or (x y : BitVec 64) (k : Nat) (h : x.toNat < 2 ^ k) (h' : y.toNat < 2 ^ k) : (x ||| y).toNat < 2 ^ k := by
  rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow h h'
theorem bits_xor (x y : BitVec 64) (k : Nat) (h : x.toNat < 2 ^ k) (h' : y.toNat < 2 ^ k) : (x ^^^ y).toNat < 2 ^ k := by
  rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow h h'
theorem bits_shift (x : BitVec 64) (k n : Nat) (h : x.toNat < 2 ^ k) : (x <<< n).toNat < 2 ^ (k + n) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
  rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos n)

theorem ofInt_bits (x : BitVec 64) (k : Nat) (h : x.toNat < 2 ^ k) : (BitVec.ofInt 64 x.toInt).toNat < 2 ^ k := by
  rwa [again64]
theorem off_true {b : Bool} {p : Prop} (e : b = true) (h : b = false) : p := by subst e; cases h
theorem off_false {b : Bool} {p : Prop} (e : b = false) (h : b = true) : p := by subst e; cases h
theorem two_flags {b : Bool} (e : b = true) (h : b = false) : False := by subst e; cases h

theorem smaller_now {S : Type} {m : S → Nat} {ms : List (S → Nat)} {t s : S} (h : m t < m s) : Smaller (m :: ms) t s :=
  ⟨Nat.le_of_lt h, Or.inl h⟩
theorem smaller_later {S : Type} {m : S → Nat} {ms : List (S → Nat)} {t s : S} (h : m t ≤ m s) (k : Smaller ms t s) : Smaller (m :: ms) t s :=
  ⟨h, Or.inr k⟩
theorem cond_of_true {b : Bool} {x y : Int} (h : b = true) : cond b x y = x := by subst h; rfl
theorem cond_of_false {b : Bool} {x y : Int} (h : b = false) : cond b x y = y := by subst h; rfl

theorem toNat_small {w : Nat} (b : BitVec w) (n : Int) (h : ((2 ^ w : Nat) : Int) = n) : (b.toNat : Int) < n := by
  have := b.isLt; omega

theorem small64 {w : Nat} (h : w < 64) (b : BitVec w) : (BitVec.ofNat 64 b.toNat).toInt = (b.toNat : Int) := by
  have h1 := b.isLt
  have h2 : 2 ^ w ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), h3]
theorem byte8 (b : BitVec 8) : (BitVec.ofNat 64 b.toNat).toInt = (b.toNat : Int) := small64 (by omega) b
theorem byte16 (b : BitVec 16) : (BitVec.ofNat 64 b.toNat).toInt = (b.toNat : Int) := small64 (by omega) b
theorem byte32 (b : BitVec 32) : (BitVec.ofNat 64 b.toNat).toInt = (b.toNat : Int) := small64 (by omega) b
theorem cut_len {a b : Int} {n : Nat} (h : 0 ≤ a ∧ a ≤ b ∧ b ≤ n) : ((min b.toNat n - a.toNat : Nat) : Int) = b - a := by omega
theorem take_len {b : Int} {n : Nat} (h : 0 ≤ b ∧ b ≤ n) : ((min b.toNat n : Nat) : Int) = b := by omega
theorem drop_len {a : Int} {n : Nat} (h : 0 ≤ a ∧ a ≤ n) : ((n - a.toNat : Nat) : Int) = n - a := by omega
theorem cut_from_any {b : Int} {n k : Nat} (h : (k : Int) ≤ b ∧ b ≤ n) : ((min b.toNat n - k : Nat) : Int) = b - (k : Int) := by omega
theorem cut_to_any {a : Int} {n k : Nat} (h : 0 ≤ a ∧ a ≤ (k : Int) ∧ (k : Int) ≤ n) : ((min k n - a.toNat : Nat) : Int) = (k : Int) - a := by omega
theorem take_to_any {n k : Nat} (h : (k : Int) ≤ n) : ((min k n : Nat) : Int) = (k : Int) := by omega
theorem drop_from_any {n k : Nat} (h : (k : Int) ≤ n) : ((n - k : Nat) : Int) = n - (k : Int) := by omega
-- The same for constants, which simp only finds in this form.
theorem cut_from {b : Int} {n k : Nat} (h : ((OfNat.ofNat k : Nat) : Int) ≤ b ∧ b ≤ n) : ((min b.toNat n - no_index (OfNat.ofNat k : Nat) : Nat) : Int) = b - ((OfNat.ofNat k : Nat) : Int) := cut_from_any h
theorem cut_to {a : Int} {n k : Nat} (h : 0 ≤ a ∧ a ≤ ((OfNat.ofNat k : Nat) : Int) ∧ ((OfNat.ofNat k : Nat) : Int) ≤ n) : ((min no_index (OfNat.ofNat k : Nat) n - a.toNat : Nat) : Int) = ((OfNat.ofNat k : Nat) : Int) - a := cut_to_any h
theorem take_to {n k : Nat} (h : ((OfNat.ofNat k : Nat) : Int) ≤ n) : ((min no_index (OfNat.ofNat k : Nat) n : Nat) : Int) = ((OfNat.ofNat k : Nat) : Int) := take_to_any h
theorem drop_from {n k : Nat} (h : ((OfNat.ofNat k : Nat) : Int) ≤ n) : ((n - no_index (OfNat.ofNat k : Nat) : Nat) : Int) = n - ((OfNat.ofNat k : Nat) : Int) := drop_from_any h

theorem int_eq (a b : Nat) : (a = b) = ((a : Int) = (b : Int)) := by simp only [Int.natCast_inj]
theorem int_lt (a b : Nat) : (a < b) = ((a : Int) < (b : Int)) := by simp only [Int.ofNat_lt]
theorem int_le (a b : Nat) : (a ≤ b) = ((a : Int) ≤ (b : Int)) := by simp only [Int.ofNat_le]

theorem pair_eq {α β : Type} {a a' : α} {b b' : β} (h : a = a') (k : b = b') : (a, b) = (a', b') := by rw [h, k]

theorem bits_of_int {w : Nat} (b : BitVec w) (h : w ≤ 64) : (BitVec.ofInt 64 (b.toNat : Int)).toNat < 2 ^ w := by
  have : (BitVec.ofInt 64 (b.toNat : Int)) = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [this]; exact bits_of b h

theorem either {b : Bool} {p : Prop} (yes : b = true → p) (no : ¬ b = true → p) : p := by cases b with
  | true => exact yes rfl
  | false => exact no (by decide)

/-! ### Lists of numbers that grow -/

/-- More than every number of the code. -/
def tooHigh : Int := 18446744073709551616
/-- The last number of a list if none is smaller than `m` or than one before it. Otherwise it is too high. -/
def highFrom : Int → List Int → Int
  | m, [] => m
  | m, x :: l => if m ≤ x then highFrom x l else tooHigh
/-- So `high l ≤ n` says that the numbers in `l` grow, and are between 0 and `n`. -/
def high (l : List Int) : Int := highFrom 0 l

theorem highFrom_push {y : Int} : ∀ (l : List Int) (m : Int), highFrom m l ≤ y → y < 18446744073709551616 → highFrom m (l ++ [y]) = y
  | [], m, h, _ => if_pos h
  | x :: l, m, h, b => by
    unfold highFrom at h
    show (if m ≤ x then highFrom x (l ++ [y]) else tooHigh) = y
    split at h
    · rw [if_pos ‹_›]; exact highFrom_push l x h b
    · unfold tooHigh at h; omega
theorem high_push (l : List Int) (y : Int) (h : high l ≤ y) (b : y < 18446744073709551616) : high (l ++ [y]) = y := highFrom_push l 0 h b
theorem high_nil : high [] = 0 := rfl
theorem high_zero : high [0] = 0 := rfl
theorem high_zeros (n : Nat) : high (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem highFrom_least : ∀ (l : List Int) (m : Int), m ≤ highFrom m l ∨ tooHigh ≤ highFrom m l
  | [], m => .inl (Int.le_refl m)
  | x :: l, m => by
    unfold highFrom
    have := highFrom_least l x
    split <;> omega
theorem high_least (l : List Int) : 0 ≤ high l := by
  have := highFrom_least l 0
  unfold tooHigh at this; unfold high; omega
theorem highFrom_read : ∀ (l : List Int) (m : Int), highFrom m l < tooHigh → ∀ i : Nat, i < l.length → m ≤ (l[i]?).getD 0 ∧ (l[i]?).getD 0 ≤ highFrom m l
  | [], _, _, _, h => by simp at h
  | x :: l, m, h, i, hi => by
    unfold highFrom at h ⊢
    split at h
    · rw [if_pos ‹_›]
      have := highFrom_least l x
      cases i with
      | zero => exact ⟨‹_›, by show x ≤ _; omega⟩
      | succ i => have := highFrom_read l x h i (by simpa using hi); exact ⟨Int.le_trans ‹_› this.1, this.2⟩
    · omega
theorem high_read (l : List Int) (i : Nat) : 18446744073709551616 ≤ high l ∨ (0 ≤ (l[i]?).getD 0 ∧ (l[i]?).getD 0 ≤ high l) := by
  by_cases h : high l < 18446744073709551616
  · right
    by_cases c : i < l.length
    · exact highFrom_read l 0 h i c
    · rw [List.getElem?_eq_none (by omega)]; exact ⟨Int.le_refl 0, high_least l⟩
  · left; omega
theorem highFrom_pair : ∀ (l : List Int) (m : Int), highFrom m l < tooHigh → ∀ i j : Nat, i ≤ j → j < l.length → (l[i]?).getD 0 ≤ (l[j]?).getD 0
  | [], _, _, _, _, _, h => by simp at h
  | x :: l, m, h, i, j, ij, hj => by
    unfold highFrom at h
    split at h
    · cases i with
      | zero => cases j with
        | zero => exact Int.le_refl _
        | succ j => exact (highFrom_read l x h j (by simpa using hj)).1
      | succ i => cases j with
        | zero => omega
        | succ j => exact highFrom_pair l x h i j (by omega) (by simpa using hj)
    · omega
theorem high_pair (l : List Int) (i j : Nat) : 18446744073709551616 ≤ high l ∨ (j : Int) < (i : Int) ∨ (l.length : Int) ≤ (j : Int) ∨ (l[i]?).getD 0 ≤ (l[j]?).getD 0 := by
  by_cases h : high l < 18446744073709551616
  · by_cases c : i ≤ j ∧ j < l.length
    · exact .inr (.inr (.inr (highFrom_pair l 0 h i j c.1 c.2)))
    · omega
  · left; omega

/-- Whether to look at whether lists of numbers grow, at the sum of two counters in
opposite directions, and at comparisons that a function returned. -/
initialize growing : IO.Ref Bool ← IO.mkRef false

/-! ### Trying the code on examples -/

/-- A number that depends on `seed` and `i`. -/
def dice (seed i : Nat) : Nat := (((seed * 7919 + i * 104729 + 12345) * 1103515245 + 12345) % 2147483648) / 1024

class Sample (α : Type) where
  make : List Int → Nat → α

/-- Mostly small numbers, and sometimes one from the code. -/
instance : Sample Int := ⟨fun ns seed => if dice seed 3 % 8 == 0 then ns.getD (dice seed 4 % (ns.length + 1)) 0 else (dice seed 5 % 14 : Nat) - 1⟩
instance : Sample Nat := ⟨fun ns seed => (Sample.make ns seed : Int).toNat⟩
instance {w : Nat} : Sample (BitVec w) := ⟨fun ns seed => BitVec.ofInt w (match dice seed 3 % 3 with
  | 0 => (dice seed 7 % 5 : Nat) / 4 + ns.getD (dice seed 4 % (ns.length + 1)) 0
  | 1 => (dice seed 5 % 7 : Nat)
  | _ => (dice seed 6 % 26 + 97 : Nat))⟩
instance : Sample Bool := ⟨fun _ seed => dice seed 1 % 2 == 0⟩
/-- Lists with only a few different elements, because loops often look for one. Many have
one constant from the code in several places. -/
instance {α : Type} [Sample α] : Sample (List α) := ⟨fun ns seed =>
  let kinds := 1 + dice seed 1 % 5
  let one := [ns.getD (dice seed 8 % (ns.length + 1)) 0]
  (List.range (dice seed 2 % 11)).map fun i =>
    let s := dice (seed + i) 7
    Sample.make (if s % 3 == 0 && dice seed 9 % 2 == 0 then one else ns) (dice seed (s % kinds))⟩
instance {α β : Type} [Sample α] [Sample β] : Sample (α × β) := ⟨fun ns seed => (Sample.make ns (dice seed 11), Sample.make ns (dice seed 13))⟩

/-- The states of a loop. -/
def trace {S : Type} (next : S → List S) : Nat → S → List S
  | 0, _ => []
  | n + 1, s => s :: match next s with
    | t :: _ => trace next n t
    | [] => []

/-- States that are a little different from a given one. Some of them never happen, but
facts that are true before every pass must not allow a pass that makes them wrong. -/
class Near (α : Type) where
  ints : α → List Int
  put : α → List Int → α × List Int
  other : List Int → Nat → α → α

instance : Near Int := ⟨fun x => [x], fun x l => match l with | y :: l => (y, l) | [] => (x, []), fun _ _ x => x⟩
instance : Near Bool := ⟨fun _ => [], fun x l => (x, l), fun _ seed x => if dice seed 1 % 3 == 0 then !x else x⟩
instance {α : Type} [Sample α] : Near (List α) := ⟨fun _ => [], fun x l => (x, l), fun ns seed x => match dice seed 1 % 5 with
  | 0 => x ++ [Sample.make ns (dice seed 2)]
  | 1 => x.dropLast
  | 2 => Sample.make ns (dice seed 3)
  | _ => x⟩
instance (priority := low) {α : Type} : Near α := ⟨fun _ => [], fun x l => (x, l), fun _ _ x => x⟩
instance {α β : Type} [Near α] [Near β] : Near (α × β) := ⟨fun (a, b) => Near.ints a ++ Near.ints b,
  fun (a, b) l => let (a, l) := Near.put a l; let (b, l) := Near.put b l; ((a, b), l),
  fun ns seed (a, b) => (Near.other ns (dice seed 21) a, Near.other ns (dice seed 22) b)⟩

def nearTo {S : Type} [Near S] (ns : List Int) (n : Nat) (s : S) : List S :=
  let xs := Near.ints s
  let start := xs.foldl (fun h x => dice h (x.toNat + 1)) 7
  s :: (List.range n).map fun k =>
    let seed := dice start k
    let s := if dice seed 9 % 2 == 0 then s else one ns s (dice seed 10)
    one ns s seed
where
  one (ns : List Int) (s : S) (seed : Nat) : S :=
    let xs := Near.ints s
    let i := dice seed 1 % xs.length
    let j := dice seed 2 % xs.length
    let d : Int := (dice seed 3 % 7 : Nat) - 3
    let change (ys : List Int) : S := (Near.put s ys).1
    match dice seed 4 % 6 with
    | 0 => change (xs.set i (xs.getD i 0 + d))
    | 1 => change (xs.set i (xs.getD j 0 + d / 3))
    | 2 => change ((xs.set i (xs.getD i 0 + d)).set j (xs.getD j 0 + d))
    | 3 => change (xs.set i (Sample.make ns seed))
    | 4 => change (xs.set i (dice seed 5 % (if dice seed 6 % 4 == 0 then 300 else 12) : Nat))
    | _ => Near.other ns seed s

unsafe def evalRowsUnsafe (e : Expr) : MetaM (List (List (List Int))) := do
  let t := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int)))
  evalExpr (List (List (List Int))) t e
@[implemented_by evalRowsUnsafe] opaque evalRows (e : Expr) : MetaM (List (List (List Int)))

/-- How much fuel a call gets that is only an example. -/
def exampleFuel : Nat := 200

def listOf (type : Expr) : Expr := mkApp (mkConst ``List [0]) type
def listLit (type : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) type x l) (mkApp (mkConst ``List.nil [0]) type)
/-- `xs.flatMap f` -/
def eachIn (xs f : Expr) : MetaM Expr := mkAppM ``List.flatMap #[f, xs]

/-! ### Facts to try -/

/-- A number that depends on the variables: one of them, the length of a list, or a sum. -/
structure Col where
  e : Expr
  flag : Bool := false
  /-- Whether no pass changes it. -/
  fixed : Bool := false
  sum : Bool := false
  deriving Inhabited

structure Guard where
  /-- A flag and its value. -/
  flag : Option (Nat × Bool) := none
  /-- A number that is a constant, or is not. -/
  num : Option (Nat × Int × Bool) := none
  deriving BEq, Hashable, Inhabited, Repr

inductive Kind where
  /-- `a ≤ b + k`, where a missing part is 0 -/
  | le (a b : Option Nat) (k : Int)
  | holds (a : Nat)
  /-- The variables with these numbers are equal. -/
  | same (i j : Nat)
  deriving BEq, Hashable, Inhabited, Repr

structure Cand where
  guard : Guard := {}
  kind : Kind
  deriving BEq, Hashable, Inhabited, Repr

def int (k : Int) : Expr := toExpr k
def isTrue_ (b : Expr) (v : Bool) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (toExpr v)
def intEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Int) a b

def lePart (vals : Array Expr) (a b : Option Nat) (k : Int) : Expr :=
  let part (x : Option Nat) (k : Int) : Expr := match x with
    | none => int k
    | some i => if k == 0 then vals[i]! else mkIntAdd vals[i]! (int k)
  let (x, y) := if k < 0 && a.isSome then (part a (-k), part b 0) else (part a 0, part b k)
  mkIntLE x y

/-- What `c` says if the numbers are `vals` and the variables `vars`. -/
def Cand.says (c : Cand) (vals vars : Array Expr) : MetaM Expr := do
  let body ← match c.kind with
    | .le a b k => pure (lePart vals a b k)
    | .holds a => pure (isTrue_ vals[a]! true)
    | .same i j => mkEq vars[j]! vars[i]!
  let body := match c.guard.num with
    | none => body
    | some (i, k, v) => let e := intEq vals[i]! (int k); .forallE `h (if v then e else mkNot e) body .default
  return match c.guard.flag with
    | none => body
    | some (i, v) => .forallE `h (isTrue_ vals[i]! v) body .default

/-- The numbers that say how large these variables are. -/
def colsOf (vars : Array Expr) (fixed : Bool) : MetaM (Array Col) := do
  let mut out := #[]
  for x in vars do
    let t ← whnfR (← inferType x)
    if t.isConstOf ``Int then out := out.push { e := x, fixed }
    else if t.isAppOfArity ``List 1 then 
      out := out.push { e := ← lengthOf x, fixed }
      if t.appArg!.isConstOf ``Int then if ← growing.get then out := out.push { e := mkApp (mkConst ``high) x, fixed }
    else if t.isConstOf ``Bool then out := out.push { e := x, flag := true, fixed }
    else if t.isAppOfArity ``BitVec 1 then out := out.push { e := ← toInteger (← mkAppM ``BitVec.toNat #[x]), fixed }
  return out

/-- At most `n` examples, from everywhere in `xs`. -/
def someOf {α : Type} (n : Nat) (xs : List α) : List α :=
  let k := (xs.length + n - 1) / n
  if k ≤ 1 then xs else (xs.zipIdx.filter fun (_, i) => i % k == 0).map (·.1)

/-- The numbers in the code. -/
partial def constantsIn (es : Array Expr) : Array Int := Id.run do
  let rec visit (e : Expr) : StateM (Array Int) Unit := do
    let found (n : Int) : StateM (Array Int) Unit := modify fun out => if out.contains n then out else out.push n
    if let some n := number? e then return ← found n
    match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => if let some n := n.rawNatLit? then found n
    | (``BitVec.ofNat, #[_, n]) => if let some n := n.nat? then found n else visit n
    | (``BitVec.ofInt, #[_, x]) | (``BitVec.toInt, #[_, x]) | (``BitVec.toNat, #[_, x]) => visit x
    | _ => match e with
      | .lam _ _ b _ => visit b
      | _ => e.getAppArgs.forM visit
  return ((es.forM visit).run #[]).2

/-- The constants in the generated code that `e` runs. -/
partial def constantsOf (e : Expr) : MetaM (Array Int) := do
  let env ← getEnv
  let rec visit (e : Expr) : StateM (Std.HashSet Expr × NameSet × Array Int) Unit := do
    if !e.isApp && !e.isLambda && !e.isLet && !e.isConst then return
    if (← get).1.contains e then return
    modify fun (a, b, c) => (a.insert e, b, c)
    let found (n : Expr) : StateM (Std.HashSet Expr × NameSet × Array Int) Unit := do
      if let .lit (.natVal n) := n then
        modify fun (a, b, c) => (a, b, if n < 65536 && !c.contains (n : Int) then c.push n else c)
    match e with
    | .lam _ _ b _ => visit b
    | .letE _ _ v b _ => visit v; visit b
    | .const n _ =>
      if (← get).2.1.contains n || n.isInternal then return
      modify fun (a, b, c) => (a, b.insert n, c)
      -- Only the code of this module, and not what Lean comes with.
      if let some i := env.getModuleIdxFor? n then
        if (`Lean).isPrefixOf env.header.moduleNames[i]! || (`Init).isPrefixOf env.header.moduleNames[i]! || (`Std).isPrefixOf env.header.moduleNames[i]! then return
      if let some (.defnInfo d) := env.find? n then visit d.value
    | _ =>
      match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, n, _]) => found n
      | (``BitVec.ofNat, #[_, n]) => found n; visit n
      | (``BitVec.ofInt, #[_, x]) | (``BitVec.toInt, #[_, x]) | (``BitVec.toNat, #[_, x]) => visit x
      | _ => visit e.getAppFn; e.getAppArgs.forM visit
  let (_, _, _, out) := (visit e).run ({}, {}, #[])
  return out

/-- Some of `rows`, from each group with the same `kind`. -/
def spread [BEq κ] [Hashable κ] (kind : Array Int → κ) (n : Nat) (rows : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut groups : Std.HashMap κ (Array (Array Int)) := {}
  for r in rows do groups := groups.alter (kind r) fun g => some ((g.getD #[]).push r)
  let each := n / max groups.size 1 + 1
  let mut out := #[]
  for (_, g) in groups do
    for i in [0:g.size] do if i % (g.size / each + 1) == 0 then out := out.push g[i]!
  return out

def value (row : Array Int) (x : Option Nat) : Int := match x with | some i => row[i]! | none => 0

def Guard.on (g : Guard) (row : Array Int) : Bool :=
  (match g.flag with | some (i, v) => (row[i]! == 1) == v | none => true) &&
  (match g.num with | some (i, k, v) => (row[i]! == k) == v | none => true)

/-- What is true in all examples. `limits` are the constants that a number may be
compared with, and `weak` says how much less than what they show is worth a try. -/
def guess (cols : Array Col) (guards : Array Guard) (limits consts : Array Int) (rows : Array (Array Int)) (keep : Option Nat → Option Nat → Bool) : Array Cand := Id.run do
  let mut out := #[]
  let nums := (Array.range cols.size).filter fun i => !cols[i]!.flag
  let sides : Array (Option Nat) := #[none] ++ nums.map some
  let limits := limits.insertionSort (· < ·)
  let mut best : Std.HashMap (Guard × Option Nat × Option Nat) Int := {}
  for g in guards do
    let rows := rows.filter g.on
    if rows.isEmpty then continue
    let weaker := (if g.flag.isSome then #[{ g with flag := none }] else #[]) ++ (if g.num.isSome then #[{ g with num := none }] else #[]) ++ #[{}]
    for a in sides do
      for b in sides do
        if a == b || !keep a b then continue
        if let some (i, _, true) := g.num then if a == some i || b == some i then continue
        let most := rows.foldl (fun m r => max m (value r a - value r b)) (value rows[0]! a - value rows[0]! b)
        let k? : Option Int :=
          -- A constant from the code is only a limit if some example gets there.
          if b.isNone then if consts.contains most then some most else limits.find? (most ≤ ·)
          else if a.isNone then if consts.contains (-most) then some most else (limits.reverse.find? (· ≤ -most)).map (- ·)
          else if most ≤ 1 then some (max most (-2)) else none
        let some k := k? | continue
        if weaker.any fun w => w != g && (best.get? (w, a, b)).any (· ≤ k) then continue
        best := best.insert (g, a, b) k
        -- That a length is not negative is known.
        if a.isNone && k == 0 && (cols[b.get!]!.e.isAppOf ``Nat.cast) then continue
        out := out.push { guard := g, kind := .le a b k }
  return out

def Guard.implies (g h : Guard) : Bool := (h.flag.isNone || h.flag == g.flag) && (h.num.isNone || h.num == g.num)

/-- Which other facts `cands[i]` follows from, if it does. -/
def followsFrom (cands : Array Cand) (without : Nat → Bool) (sure : Array (Option Nat × Option Nat × Int)) (i : Nat) : Option (Array Nat) := Id.run do
  let .le a b k := cands[i]!.kind | return none
  let mut edges : Array (Option Nat × Option Nat × Int × Option Nat) := sure.map fun (x, y, w) => (x, y, w, none)
  for h : j in [0:cands.size] do
    if i == j || without j || !cands[i]!.guard.implies cands[j].guard then continue
    if let .le x y w := cands[j].kind then edges := edges.push (x, y, w, some j)
  -- The least `k` with `a ≤ b + k`, and the last step to it.
  let mut far : Std.HashMap (Option Nat) (Int × Option Nat × Option Nat) := ({} : Std.HashMap _ _).insert a (0, a, none)
  for _ in [0:5] do
    let mut changed := false
    for (x, y, w, j) in edges do
      if let some (d, _, _) := far.get? x then
        if y != a && (far.get? y).all (d + w < ·.1) then
          far := far.insert y (d + w, x, j)
          changed := true
    if !changed then break
  let some (d, _, _) := far.get? b | return none
  if d > k then return none
  let mut used := #[]
  let mut at_ := b
  for _ in [0:12] do
    if at_ == a then return some used
    let some (_, x, j) := far.get? at_ | return none
    used := used ++ j.toArray
    at_ := x
  return none

/-- The facts that follow from the others, with what they follow from. -/
def redundant (cands : Array Cand) (dead : Std.HashSet Nat) (sure : Array (Option Nat × Option Nat × Int)) : Std.HashMap Nat (Array Nat) := Id.run do
  let mut out : Std.HashMap Nat (Array Nat) := {}
  let cost (c : Cand) : Nat := (if c.guard.flag.isSome then 1 else 0) + (if c.guard.num.isSome then 2 else 0) +
    (match c.kind with | .le (some _) (some _) _ => 0 | .le _ _ 0 => 0 | _ => 3)
  let order := (Array.range cands.size).insertionSort fun i j => cost cands[i]! > cost cands[j]!
  for i in order do
    if dead.contains i then continue
    let out' := out
    if let some used := followsFrom cands (fun j => dead.contains j || out'.contains j) sure i then out := out.insert i used
  return out

/-- What to try once `c` turned out to be wrong. -/
def Cand.weaker? (c : Cand) (limits : Array Int) : Option Cand := match c.kind with
  | .le (some a) none k => (limits.insertionSort (· < ·)).find? (k < ·) |>.map fun k => { c with kind := .le (some a) none k }
  | .le none (some b) k => (limits.insertionSort (· > ·)).find? (· < -k) |>.map fun k => { c with kind := .le none (some b) (-k) }
  | .le (some a) (some b) k => if k < 1 then some { c with kind := .le (some a) (some b) (k + 1) } else none
  | _ => none

/-! ### Following the code -/

/-- What a function with a loop, or two of them side by side, does. -/
structure Fn where
  ns : Name
  step : Name
  given : Array Expr
  returned : Array Expr
  deriving Inhabited

def fnOf (call : Expr) : MetaM Fn := do
  let some n := call.getAppFn.constName? | throwError "no function"
  let step := (← inferType call).getAppFn.constName!
  return ⟨n.getPrefix, step, ← ctorTypes (step ++ `next), ← ctorTypes (step ++ `done)⟩

def Fn.done (fn : Fn) (rs : Array Expr) : Expr := mkAppN (mkConst (fn.step ++ `done)) rs
def Fn.next (fn : Fn) (ss : Array Expr) : Expr := mkAppN (mkConst (fn.step ++ `next)) ss

/-- For the constructor `ctor` of the type of `e` a list with its arguments, and otherwise an empty one. -/
def Fn.read (fn : Fn) (ctor : String) (e : Expr) : MetaM Expr := do
  let info ← getConstInfoInduct fn.step
  let T ← product (← ctorTypes (fn.step ++ .mkSimple ctor))
  let alts ← info.ctors.toArray.mapM fun (c : Name) => do
    let type ← inferType (mkConst c)
    forallTelescope type fun ys _ => do
      mkLambdaFVars ys (listLit T (← if lastName c == ctor then return #[← tuple ys] else return #[]))
  let motive := .lam `x (mkConst fn.step) (listOf T) .default
  return mkAppN (mkConst (fn.step ++ `casesOn) [1]) (#[motive, e] ++ alts)

/-- Several values side by side. -/
def sideBySide (es : Array Expr) : MetaM Expr := tuple es
def besides (n : Nat) (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut e := e
  for _ in [1:n] do
    out := out.push (e.getArg! 2)
    e := e.getArg! 3
  return out.push e

inductive Item where
  | cond (c dec : Expr) (val : Bool) (h : Expr)
  | call (id : Nat)
  deriving Inhabited

/-- Whether a guess is true for the numbers from `at_` on in a row. -/
def Cand.holds (c : Cand) (row : Array Int) (at_ : Nat) : Bool := match c.kind with
  | .le a b k =>
    let get (x : Option Nat) : Int := match x with | some i => row[at_ + i]! | none => 0
    if get a ≤ get b + k then true else
      !((match c.guard.flag with | some (i, v) => (row[at_ + i]! == 1) == v | none => true) &&
        (match c.guard.num with | some (i, k, v) => (row[at_ + i]! == k) == v | none => true))
  | _ => true

/-- Leave out guesses that are true in the examples but do not stay true after a pass, and
try weaker ones instead. A row has the numbers before and after a pass, `n` of each. -/
def staying (cands : Array Cand) (guards : Array Guard) (limits : Array Int) (rows : Array (Array Int)) (n : Nat) : Array Cand := Id.run do
  let mut all := cands
  let mut seen : Std.HashSet Cand := cands.foldl (·.insert ·) {}
  let mut dead : Array Bool := cands.map fun _ => false
  -- For each row the first guess that is wrong before the pass.
  let mut todo := (Array.range rows.size).map fun i => (i, 0)
  let mut waiting : Std.HashMap Nat (Array (Nat × Nat)) := {}
  while !todo.isEmpty do
    let (r, from_) := todo.back!
    todo := todo.pop
    let row := rows[r]!
    let mut wrong := none
    for j in [from_:all.size] do
      if !dead[j]! && !all[j]!.holds row 0 then wrong := some j; break
    if let some j := wrong then
      waiting := waiting.insert j ((waiting.getD j #[]).push (r, j))
      continue
    let mut more := false
    for j in [0:all.size] do
      if dead[j]! || all[j]!.holds row n then continue
      let c := all[j]!
      dead := dead.set! j true
      todo := todo ++ waiting.getD j #[]
      waiting := waiting.erase j
      for c in (c.weaker? limits).toArray ++ (guards.filter fun g => g != c.guard && g.implies c.guard).map ({ c with guard := · }) do
        if seen.contains c || all.size > 3000 then continue
        seen := seen.insert c
        all := all.push c
        dead := dead.push false
        more := true
    if more then todo := todo.push (r, 0)
  return (Array.range all.size).filterMap fun j => if dead[j]! then none else some all[j]!

/-- A set of facts about some numbers, and the variables that prove them if they are true. -/
structure Facts where
  vals : Array Expr
  vars : Array Expr
  cands : IO.Ref (Array Cand)
  hyps : IO.Ref (Array Expr)
  dead : IO.Ref (Std.HashSet Nat)
  /-- Those that follow from the others, with what they follow from. -/
  extra : IO.Ref (Std.HashMap Nat (Array Nat))
  sure : Array (Option Nat × Option Nat × Int) := #[]
  /-- What a guess can be limited to. -/
  guards : Array Guard := #[]
  /-- Which numbers the code brings together, if this is known. -/
  near : Array (Array Bool) := #[]

/-- Look again at the facts that followed from `gone`, and at those from number `first` on. -/
def Facts.again (f : Facts) (gone first : Nat) : BaseIO Unit := do
  let (cands, dead) := (← f.cands.get, ← f.dead.get)
  let mut extra ← f.extra.get
  let todo := (extra.toArray.filter fun (_, from_) => from_.contains gone).map (·.1)
  for i in todo do extra := extra.erase i
  for i in todo ++ (Array.range cands.size).extract first cands.size do
    let extra' := extra
    if let some used := followsFrom cands (fun j => dead.contains j || extra'.contains j) f.sure i then extra := extra.insert i used
  f.extra.set extra

def Facts.reduce (f : Facts) : BaseIO Unit := do f.extra.set (redundant (← f.cands.get) (← f.dead.get) f.sure)

structure Contract where
  /-- What the calls get, and the calls as functions of that and the fuel. -/
  args : Array Expr
  types : Array Expr
  calls : Expr
  fns : Array Fn
  /-- Examples for what they get. -/
  samples : Expr
  pre : IO.Ref (Array Cand)
  preDead : IO.Ref (Std.HashSet Nat)
  preCols : Array Col
  /-- The numbers that the results are, as functions of the inputs and results. -/
  cols : Array Expr
  limits : Array Int
  /-- The theorem with the numbers of what it needs and says. -/
  proved : IO.Ref (Option (Array Nat × Array Nat × Expr))

structure Call where
  id : Nat
  call : Expr
  fn : Fn
  R : Expr
  r : Expr
  ends : Expr
  items : Array Item
  own : Contract
  ownSays : Facts
  other : Option (Nat × Contract × Facts)

inductive Node where
  | leaf (i : Nat) (e : Expr)
  | ite (e s : Expr) (hy hn : Expr) (yes no : Node)
  | known (e s : Expr) (val : Bool) (h : Expr) (rest : Node)
  | call (e : Expr) (id : Nat) (casts : Array (Expr × Expr)) (rest : Node)
  deriving Inhabited

structure Leaf where
  items : Array Item
  out : Array Expr
  deriving Inhabited

/-! ### Linear arithmetic at one place in the code -/

/-- Something that was added to the context of a place: a name for a number, or a fact with its proof. -/
inductive Def where
  | term (v e : Expr)
  | fact (h type proof : Expr)
  deriving Inhabited

/-- What to know about a guess before it is used. -/
structure Tag where
  hyp : FVarId
  /-- The variables that it speaks about. -/
  vars : Array FVarId
  /-- Whether it has an unusual constant, or is only true in some cases. -/
  odd : Bool
  /-- Whether the code never brings the numbers in it together. -/
  far : Bool := false
  deriving Inhabited

/-- The guesses that proofs already use. They have to be proved anyway, so other proofs use them first. -/
initialize wanted : IO.Ref (Std.HashSet FVarId) ← IO.mkRef {}

/-- What is known at one place of the code. -/
structure Place where
  items : Array Item
  sets : Array Facts
  /-- Other facts, with their proofs. -/
  given : Array (Expr × Expr) := #[]
  lctx : LocalContext := {}
  /-- What linear arithmetic can use. -/
  facts : Array Expr := #[]
  tags : Array (Option Tag) := #[]
  defs : Array Def := #[]
  /-- The names of all of them, and what these stand for outside of this place. -/
  names : Array Expr := #[]
  values : Array Expr := #[]
  /-- The known values of flags. -/
  flags : Array (Expr × Bool × Expr) := #[]
  /-- Facts that need to know whether a number is a constant. -/
  open_ : Array ((Expr × Int × Bool) × Expr × Tag) := #[]
  seen : Array Expr := #[]
  /-- Names for what linear arithmetic does not look into. -/
  atoms : Std.HashMap Expr Expr := {}
  no : Option Expr := none
  /-- Conditions with numbers that may still wrap around, as far as is known, and their proofs. -/
  later : Array (Expr × Expr) := #[]
  /-- How many facts of each set were read, and which ones the rest depends on. -/
  taken : Array (Std.HashSet Nat) := #[]
  uses : Std.HashSet FVarId := {}
  /-- The facts and conditions that proofs here can use. -/
  allowed : Std.HashSet FVarId := {}
  ready : Bool := false
  deriving Inhabited

abbrev PlaceM := StateRefT Place MetaM

def here (x : MetaM α) : PlaceM α := do withLCtx (← get).lctx (← getLocalInstances) x

/-- A proof of `False` from these facts. -/
def refute? (facts : Array Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
    withReducibleAndInstances <| Omega.omega facts.toList m.mvarId!
    return some (← general (← instantiateMVars m))
  catch _ =>
    saved.restore
    return none
where
  /-- The same proof for any numbers. Names are replaced later, and the proof should not grow then. -/
  general (proof : Expr) : MetaM Expr := do
    let used := collectFVars {} proof
    let hs := facts.filter fun h => h.isFVar && used.fvarSet.contains h.fvarId!
    let types ← hs.mapM inferType
    let all := types.foldl collectFVars used
    let xs ← (all.fvarIds.map Expr.fvar).filterM fun x => return (← inferType x).isConstOf ``Int
    let ys := xs ++ hs
    return mkAppN (← mkLambdaFVars ys proof) ys

def entails? (facts : Array Expr) (p : Expr) : MetaM (Option Expr) := do
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  withLocalDeclD `h (mkNot p) fun h => do
    let some no ← refute? (facts.push h) | return none
    return some (mkApp2 (mkConst ``Classical.byContradiction) p (← mkLambdaFVars #[h] no))

/-- Finish a proof at a place: replace what was added to the context there. -/
def close (proof : Expr) : PlaceM Expr := do
  let st ← get
  return (← instantiateMVars proof).replaceFVars st.names st.values

def define (d : Def) : PlaceM Unit := do
  let (name, value) := match d with
    | .term v e => (v, e)
    | .fact h _ p => (h, p)
  let value ← close value
  modify fun s => { s with defs := s.defs.push d, names := s.names.push name, values := s.values.push value }

/-- The parts of `e` that linear arithmetic does not look into, or `e` with these replaced. -/
partial def outside (known : Expr → Option Expr) (e : Expr) : StateM (Array Expr) Expr := do
  if e.hasLooseBVars then return e
  let all (n : Nat) : StateM (Array Expr) Expr := do
    let args := e.getAppArgs
    let mut out := args[:args.size - n].toArray
    for a in args[args.size - n:] do out := out.push (← outside known a)
    return mkAppN e.getAppFn out
  match e.getAppFnArgs with
  | (``And, _) | (``Or, _) => all 2
  | (``Not, _) => all 1
  | (``Eq, #[t, _, _]) | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) => if t.isConstOf ``Int || t.isConstOf ``Nat then all 2 else return e
  | (``HAdd.hAdd, _) | (``HSub.hSub, _) | (``HMul.hMul, _) | (``HDiv.hDiv, _) | (``HMod.hMod, _) => all 2
  | (``Neg.neg, _) | (``Int.toNat, _) => all 1
  | (``OfNat.ofNat, _) | (``False, _) | (``True, _) => return e
  | (``Nat.cast, #[_, _, n]) =>
    match n.getAppFnArgs.1 with
    | ``BitVec.toNat | ``List.length => leaf
    | _ => return e
  | (``BitVec.toInt, _) => leaf
  | _ => return e
where leaf : StateM (Array Expr) Expr := do
  if let some v := known e then return v
  modify fun s => if s.contains e then s else s.push e
  return e

def cleanLemmas : Array Name := #[``wrap64, ``wrap32, ``nat64, ``again64, ``eq_nat, ``lt_nat, ``le_nat,
  ``byte8, ``byte16, ``byte32, ``Int.natCast_add, ``Int.natCast_mul, ``Int.natCast_emod, ``Int.natCast_ediv, ``Int.cast_ofNat_Int,
  ``int_eq, ``int_lt, ``int_le, ``cut_len, ``take_len, ``drop_len, ``cut_from, ``cut_to, ``take_to, ``drop_from,
  ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul, ``BitVec.toNat_ofNat,
  ``List.length_append, ``List.length_cons, ``List.length_nil, ``List.length_take, ``List.length_drop, ``List.length_replicate, ``List.length_set,
  ``List.append_eq, ``gt_iff_lt, ``ge_iff_le, ``Int.toNat_natCast, ``Int.ofNat_eq_coe, ``ne_eq, ``not_true_eq_false, ``not_false_eq_true,
  ``true_and, ``and_true, ``false_and, ``and_false, ``if_true, ``if_false]

initialize cleaner : IO.Ref (Option (Simp.Context × Simprocs)) ← IO.mkRef none

def cleanContext : MetaM (Simp.Context × Simprocs) := do
  if let some c ← cleaner.get then return c
  let more := if ← growing.get then #[``high_push, ``high_nil, ``high_zero, ``high_zeros, ``Nat.min_self] else #[]
  let thms ← (cleanLemmas ++ more).foldlM (init := ({} : SimpTheorems)) (·.addConst ·)
  let c := (← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems), ← Simp.getSimprocs)
  cleaner.set (some c)
  return c

/-- The variables that matter for `p`. -/
def Place.about (st : Place) (p : Expr) : Array FVarId := Id.run do
  let mut vars := (collectFVars {} p).fvarIds
  for d in st.defs.reverse do
    if let .term v e := d then if vars.contains v.fvarId! then vars := vars ++ (collectFVars {} e).fvarIds
  return vars

/-- What is known without guesses, or with those that are most likely to be true. -/
def near (st : Place) (p : Expr) : Array Expr :=
  let vars := st.about p
  (st.facts.zip st.tags).filterMap fun (h, tag) =>
    if tag.elim true fun t => !t.odd && !t.far && t.vars.all vars.contains then some h else none

/-- Do a proof with as few guesses as possible. `p` is what matters for it. -/
def fewest (st : Place) (p : Expr) (prove : Array Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let vars := st.about p
  let used ← wanted.get
  let mut levels : Array (Array Expr) := #[#[], #[], #[], #[], #[]]
  let mut news : Std.HashSet FVarId := {}
  for (h, tag) in st.facts.zip st.tags do
    let n := match tag with
      | none => 0
      | some t => if used.contains t.hyp then 0 else if t.far then 4 else if t.odd then 3 else if t.vars.all vars.contains then 1 else 2
    levels := levels.modify n (·.push h)
    if n > 0 then news := news.insert h.fvarId!
  let mut facts := #[]
  for level in levels, i in [0:5] do
    if level.isEmpty && i > 0 then continue
    facts := facts ++ level
    let some h ← prove facts | continue
    let mut proof := h
    let mut dropped : Array FVarId := #[]
    let guesses (p : Expr) := (collectFVars {} p).fvarIds.filter news.contains
    let mut todo := guesses proof
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      unless (guesses proof).contains x do continue
      let less := facts.filter fun h => !dropped.contains h.fvarId! && h.fvarId! != x
      if let some h ← prove less then
        proof := h
        dropped := dropped.push x
    -- A proof from less is much shorter, because each step lists all numbers.
    for _ in [0:2] do
      let used := collectFVars {} proof
      let less := facts.filter fun h => used.fvarSet.contains h.fvarId!
      if less.size * 4 ≥ facts.size * 3 then break
      facts := less
      let some h ← prove less | break
      proof := h
    return some proof
  return none

/-- A proof with the numbers themselves in place of their names. -/
def Place.plain (st : Place) (proof : Expr) : Expr := Id.run do
  let mut names := #[]
  let mut values := #[]
  for (e, v) in st.atoms do
    if proof.containsFVar v.fvarId! then
      names := names.push v
      values := values.push e
  return proof.replaceFVars names values

/-- Prove `p`, if possible without facts that have nothing to do with it. -/
def follows? (st : Place) (p : Expr) (more : Array Expr := #[]) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  let (p', _) := (outside (st.atoms[·]?) p).run #[]
  return (← fewest st p fun facts => entails? (facts ++ more) p').map st.plain

/-- What was simplified before, with the variables that the proof uses. -/
initialize cleaned : IO.Ref (Std.HashMap Expr (Expr × Expr × Array FVarId)) ← IO.mkRef {}

/-- `e` without numbers that wrap around, as far as the facts say that they do not, and a proof that it is the same. -/
def clean (e : Expr) : PlaceM (Expr × Expr) := do
  let st ← get
  if let some (e', p, uses) := (← cleaned.get)[e]? then
    if uses.all st.allowed.contains then return (e', p)
  let (e', p) ← here do
    let (ctx, procs) ← cleanContext
    let (r, _) ← simp e ctx #[procs] (discharge? := some fun p => follows? st p)
    return (← instantiateMVars r.expr, ← instantiateMVars (← r.getProof))
  let p ← close p
  -- A range that is not known here can be known elsewhere.
  if (e'.find? fun x => x.isAppOf ``BitVec.ofInt || x.isAppOf ``Min.min).isNone then
    let own := (collectFVars {} e).fvarIds
    let uses := (collectFVars {} p).fvarIds.filter (!own.contains ·)
    cleaned.modify (·.insert e (e', p, uses))
  return (e', p)

/-- Names for the parts of `e` that linear arithmetic does not look into. -/
partial def nameAtoms (e : Expr) : PlaceM Expr := do
  let (_, new) := (outside ((← get).atoms[·]?) e).run #[]
  for a in new do
    let id ← mkFreshFVarId
    let v := Expr.fvar id
    modify fun s => { s with lctx := s.lctx.mkLocalDecl id `n (mkConst ``Int), atoms := s.atoms.insert a v }
    define (.term v a)
    if let (``Nat.cast, #[_, _, n]) := a.getAppFnArgs then
      let h ← here (mkAppM ``Int.natCast_nonneg #[n])
      push (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Int) (mkConst ``Int.instLEInt) (int 0) v) h none
      if let (``BitVec.toNat, #[w, b]) := n.getAppFnArgs then if let some w := w.nat? then
        let h ← here (mkAppM ``toNat_small #[b, int (2 ^ w), ← mkEqRefl (int (2 ^ w))])
        push (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Int) (mkConst ``Int.instLTInt) v (int (2 ^ w))) h none
  let (e', _) := (outside ((← get).atoms[·]?) e).run #[]
  return e'
where
  push (type proof : Expr) (tag : Option Tag) : PlaceM Unit := do
    let id ← mkFreshFVarId
    modify fun s => { s with
      lctx := s.lctx.mkLocalDecl id `fact type
      facts := s.facts.push (.fvar id)
      tags := s.tags.push tag }
    define (.fact (.fvar id) type proof)

def addFact (type proof : Expr) (tag : Option Tag := none) : PlaceM Unit := do
  nameAtoms.push (← nameAtoms type) proof tag

/-- A `k` with a proof of `x.toNat < 2 ^ k`. -/
partial def width? (x : Expr) : MetaM (Option (Nat × Expr)) := do
  let known (a b : Expr) := return (← width? a, ← width? b)
  match x.getAppFnArgs with
  | (``BitVec.ofInt, #[_, y]) =>
    if let (``Nat.cast, #[_, _, n]) := y.getAppFnArgs then if let (``BitVec.toNat, #[w, b]) := n.getAppFnArgs then
      if let some w := w.nat? then if w ≤ 64 then
        return some (w, ← mkAppM ``bits_of_int #[b, ← mkDecideProof (← mkAppM ``LE.le #[toExpr w, toExpr 64])])
    if let (``BitVec.toInt, #[w, z]) := y.getAppFnArgs then
      if w.nat? == some 64 then if let some (k, h) ← width? z then return some (k, ← mkAppM ``ofInt_bits #[z, toExpr k, h])
  | (``BitVec.ofNat, #[_, n]) =>
    if let some n := n.nat? then return ← literal n
    if let (``BitVec.toNat, #[w, b]) := n.getAppFnArgs then if let some w := w.nat? then
      if w ≤ 64 then return some (w, ← mkAppM ``bits_of #[b, ← mkDecideProof (← mkAppM ``LE.le #[toExpr w, toExpr 64])])
  | (``OfNat.ofNat, #[_, n, _]) => if let some n := n.rawNatLit? then return ← literal n
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) =>
    match ← known a b with
    | (_, some (k, h)) => return some (k, ← mkAppM ``bits_and #[a, b, toExpr k, h])
    | (some (k, h), _) => return some (k, ← mkAppM ``bits_and' #[a, b, toExpr k, h])
    | _ => pure ()
  | (``HOr.hOr, #[_, _, _, _, a, b]) => return ← twice ``bits_or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) => return ← twice ``bits_xor a b
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, n]) =>
    if let some n := n.nat? then if let some (k, h) ← width? a then return some (k + n, ← mkAppM ``bits_shift #[a, toExpr k, toExpr n, h])
  | _ => pure ()
  return none
where
  literal (n : Nat) : MetaM (Option (Nat × Expr)) := do
    let k := n.log2 + 1
    return some (k, ← mkDecideProof (← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[x], ← mkAppM ``HPow.hPow #[toExpr 2, toExpr k]]))
  twice (name : Name) (a b : Expr) : MetaM (Option (Nat × Expr)) := do
    let (some (k, h), some (n, h')) := (← width? a, ← width? b) | return none
    let m := max k n
    let more (x : Expr) (k : Nat) (h : Expr) := do mkAppM ``bits_more #[x, h, ← mkDecideProof (← mkAppM ``LE.le #[toExpr k, toExpr m])]
    return some (m, ← mkAppM name #[a, b, toExpr m, ← more a k h, ← more b n h'])

/-- The list and the place if `e` is a number in a list. -/
def read? (e : Expr) : Option (Expr × Expr) := do
  let (``Option.getD, #[t, get, _]) := e.getAppFnArgs | none
  guard (t.isConstOf ``Int)
  let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | none
  return (l, i)

/-- Add what is known about the numbers in `e` that come from lists that grow. -/
def addReads (e : Expr) : PlaceM Unit := do
  let add (proof : Expr) : PlaceM Unit := do addFact (← here (instantiateMVars =<< inferType proof)) proof
  for x in argsFirst e #[] do
    let some (l, i) := read? x | continue
    if x.hasLooseBVars || (← get).seen.contains x then continue
    let before := (← get).seen.filterMap read?
    modify fun s => { s with seen := s.seen.push x }
    add (← here (mkAppM ``high_read #[l, i]))
    for (l', j) in before do
      if l' == l then
        add (← here (mkAppM ``high_pair #[l, i, j]))
        add (← here (mkAppM ``high_pair #[l, j, i]))

/-- Add the ranges of the numbers in `e` that are not simpler. -/
def addRanges (e : Expr) : PlaceM Unit := do
  if ← growing.get then addReads e
  for x in argsFirst e #[] do
    if x.isAppOfArity ``List.length 2 && !x.hasFVar && !x.hasLooseBVars && !(← get).seen.contains x then
      modify fun s => { s with seen := s.seen.push x }
      let list := mkApp (mkConst ``List [0])
      let one (t v : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) t v (mkApp (mkConst ``List.nil [0]) t)
      let row := one (mkConst ``Int) (mkApp (mkConst ``Int.ofNat) x)
      let rows ← here (evalRows (one (list (list (mkConst ``Int))) (one (list (mkConst ``Int)) row)))
      let [[[n]]] := rows | continue
      let n := int n
      let type := intEq (← here (mkAppOptM ``Nat.cast #[mkConst ``Int, none, x])) n
      addFact type (← here (mkExpectedTypeHint (← mkEqRefl n) type))
    let (``BitVec.toInt, #[w, b]) := x.getAppFnArgs | continue
    if x.hasLooseBVars || w.nat? != some 64 || (← get).seen.contains x then continue
    modify fun s => { s with seen := s.seen.push x }
    let proof ← here do
      if let some (k, h) ← width? b then
        if k < 64 then
          return ← mkAppM ``bits_range #[b, toExpr k, int (2 ^ k), ← mkDecideProof (← mkAppM ``LT.lt #[toExpr k, toExpr 64]), ← mkEqRefl (int (2 ^ k)), h]
      mkAppM ``range64 #[b]
    addFact (← here (instantiateMVars =<< inferType proof)) proof

def isNum (t : Expr) : Bool := t.isConstOf ``Int || t.isConstOf ``Nat || t.isAppOfArity ``BitVec 1

/-- Whether this only compares numbers. -/
partial def compares (p : Expr) : Bool := match p.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => compares a && compares b
  | (``Not, #[a]) => compares a
  | (``Eq, #[t, _, _]) | (``Ne, #[t, _, _]) | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) | (``GE.ge, #[t, _, _, _]) | (``GT.gt, #[t, _, _, _]) => isNum t
  | _ => false

theorem nil_length {α : Type} {l : List α} (h : l = []) : (l.length : Int) = 0 := by subst h; rfl
theorem not_nil_length {α : Type} {l : List α} (h : ¬ l = []) : ¬ (l.length : Int) = 0 := fun e =>
  h (List.eq_nil_of_length_eq_zero (by omega))
theorem same_length {α : Type} {l m : List α} (h : l = m) : (l.length : Int) = (m.length : Int) := by subst h; rfl
theorem not_not_ {p : Prop} (h : ¬ ¬ p) : p := Classical.byContradiction h
theorem not_intro_ {p : Prop} (h : p) : ¬ ¬ p := fun k => k h
theorem is_false {b : Bool} (h : ¬ b = true) : b = false := by simpa using h
theorem is_true {b : Bool} (h : ¬ b = false) : b = true := by simpa using h

partial def aboutFlag (p : Expr) : Bool := match p.getAppFnArgs with
  | (``Not, #[q]) => aboutFlag q
  | (``Eq, #[t, _, _]) | (``Ne, #[t, _, _]) => t.isConstOf ``Bool
  | _ => false

/-- Add what a condition says. -/
partial def addCondition (p h : Expr) : PlaceM Unit := do
  if (← get).no.isSome then return
  match p.getAppFnArgs with
  | (``And, #[a, b]) =>
    addCondition a (mkApp3 (mkConst ``And.left) a b h)
    addCondition b (mkApp3 (mkConst ``And.right) a b h)
    return
  | (``Ne, #[_, a, b]) => return ← addCondition (mkNot (← here (mkEq a b))) h
  | (``Eq, #[t, a, b]) =>
    if t.isConstOf ``Bool then
      let v? := if b.isConstOf ``Bool.true then some true else if b.isConstOf ``Bool.false then some false else none
      if let some v := v? then modify fun s => { s with flags := s.flags.push (a, v, h) }
      if let (some v, (``Decidable.decide, #[q, _]), true) := (v?, a.getAppFnArgs, ← growing.get) then
        addCondition (if v then q else mkNot q) (← here (mkAppM (if v then ``of_decide_eq_true else ``of_decide_eq_false) #[h]))
      return
    if t.isAppOfArity ``List 1 then
      let known := closedList b
      if known then
        let h' ← here <| if b.isAppOf ``List.nil then mkAppM ``nil_length #[h] else mkAppM ``same_length #[h]
        addCondition (← here (inferType h')) h'
      return
  | (``Not, #[q]) =>
    match q.getAppFnArgs with
    | (``Not, #[r]) => return ← addCondition r (← here (mkAppM ``not_not_ #[h]))
    | (``Ne, #[_, a, b]) => return ← addCondition (← here (mkEq a b)) (← here (mkAppM ``not_not_ #[h]))
    | (``Eq, #[t, a, b]) =>
      if t.isConstOf ``Bool then
        if b.isConstOf ``Bool.true then
          let h ← here (mkAppM ``is_false #[h]); modify fun s => { s with flags := s.flags.push (a, false, h) }
          if let ((``Decidable.decide, #[q, _]), true) := (a.getAppFnArgs, ← growing.get) then addCondition (mkNot q) (← here (mkAppM ``of_decide_eq_false #[h]))
        if b.isConstOf ``Bool.false then
          let h ← here (mkAppM ``is_true #[h]); modify fun s => { s with flags := s.flags.push (a, true, h) }
        return
      if t.isAppOfArity ``List 1 then
        if b.isAppOf ``List.nil then
          let h' ← here (mkAppM ``not_nil_length #[h])
          addCondition (← here (inferType h')) h'
        return
    | _ => pure ()
  | _ => pure ()
  unless compares p do return
  let (p', same) ← clean p
  addRanges p'
  if p'.isConstOf ``True then return
  let h' ← here <| if p' == p then pure h else mkEqMP same h
  if p'.isConstOf ``False then modify fun s => { s with no := some h' }; return
  addFact p' h'
  if (p'.find? (·.isAppOf ``BitVec.ofInt)).isSome then modify fun s => { s with later := s.later.push (p, h) }
where
  closedList (b : Expr) : Bool := Id.run do
    let mut b := b
    while b.isAppOfArity ``List.cons 3 do b := b.appArg!
    return b.isAppOf ``List.nil

/-- A name for a number, whose simpler form is known. -/
def named (e : Expr) : PlaceM Expr := do
  if let some (.term v _) := (← get).defs.find? fun | .term _ e' => e' == e | _ => false then return v
  let (e', same) ← clean e
  addRanges e'
  if e' == e then return e
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLocalDecl id `n (mkConst ``Int) }
  define (.term (.fvar id) e)
  addFact (intEq (.fvar id) e') same
  return .fvar id

/-- The value of a flag, with a proof of `b = value`. -/
def flag? (b : Expr) : PlaceM (Option (Bool × Expr)) := do
  if b.isConstOf ``Bool.true || b.isConstOf ``Bool.false then return some (b.isConstOf ``Bool.true, ← here (mkEqRefl b))
  return (← get).flags.find? (·.1 == b) |>.map (·.2)

/-- Whether a number is calculated by the code. -/
def calculated (e : Expr) : Bool := (e.find? fun x => x.isConstOf ``BitVec.toInt || x.isConstOf ``List.take || x.isConstOf ``List.drop).isSome

/-- Read the facts of the sets that were not read yet. Those about calculated numbers
come `late`, because other facts say that these do not wrap around. -/
def takeFacts (late : Bool) : PlaceM Unit := do
  let sets := (← get).sets
  if (← get).taken.isEmpty then modify fun s => { s with taken := sets.map fun _ => {} }
  -- For the same two numbers, only what says the most.
  for h : i in [0:sets.size] do
    let set := sets[i]
    let (cands, hyps, dead) := (← set.cands.get, ← set.hyps.get, ← set.dead.get)
    let extra ← set.extra.get
    let already ← wanted.get
    let taken := (← get).taken[i]!
    let left := (Array.range cands.size).filter fun j => !dead.contains j && !extra.contains j && !taken.contains j
    let mut best : Std.HashMap (Option Nat × Option Nat × Bool) (Int × Nat × Expr × Expr) := {}
    let mut order := #[]
    let mut waiting := #[]
    for j in left do
      let c := cands[j]!
      let used := (match c.kind with | .le a b _ => a.toArray ++ b.toArray | _ => #[]) ++ (c.guard.num.map (·.1)).toArray
      if used.any (calculated set.vals[·]!) != late then continue
      let mut vals := set.vals
      if late then for i in used do vals := vals.set! i (← named vals[i]!)
      let mut type ← here (c.says vals set.vars)
      if !(← get).lctx.contains hyps[j]!.fvarId! then
        modify fun s => { s with lctx := s.lctx.mkLocalDecl hyps[j]!.fvarId! `more type }
      let mut proof := hyps[j]!
      if let some (k, v) := c.guard.flag then
        let some (now, h) ← flag? set.vals[k]! | continue
        if now != v then continue
        proof := mkApp proof h
        type := type.bindingBody!
      match c.kind with
      | .holds a => modify fun s => { s with flags := s.flags.push (set.vals[a]!, true, proof) }
      | .same .. => pure ()
      | .le a b k =>
        if let some (n, m, v) := c.guard.num then
          waiting := waiting.push ((vals[n]!, m, v), type.bindingBody!, proof, (a, b), k, j)
          continue
        let o := (a, b, already.contains hyps[j]!.fvarId!)
        if let some (k', _) := best.get? o then if k' ≤ k then continue
        unless best.contains o do order := order.push o
        best := best.insert o (k, j, type, proof)
    let tag (j : Nat) : Tag :=
      let c := cands[j]!
      let used := (match c.kind with | .le a b _ => a.toArray ++ b.toArray | _ => #[]).map (set.vals[·]!)
      let vars := used.foldl (fun xs e => (collectFVars xs e)) ({} : CollectFVars.State) |>.fvarIds
      let odd := match c.kind with | .le a b k => (a.isNone || b.isNone) && k.natAbs > 1 | _ => false
      { hyp := hyps[j]!.fvarId!, vars, odd := odd || c.guard.flag.isSome || c.guard.num.isSome,
        far := match c.kind with | .le (some a) (some b) _ => !set.near.isEmpty && !(set.near[a]!)[b]! | _ => false }
    for o in order do
      let some (k, _) := best.get? o | continue
      if o.2.2 then if let some (k', _) := best.get? (o.1, o.2.1, false) then if k' ≥ k then best := best.erase (o.1, o.2.1, false)
    for o in order do
      let some (_, j, type, proof) := best.get? o | continue
      addFact type proof (some (tag j))
    for (g, type, proof, o, k, j) in waiting do
      if [true, false].any fun u => (best.get? (o.1, o.2, u)).any (·.1 ≤ k) then continue
      let when_ := if g.2.2 then intEq g.1 (int g.2.1) else mkNot (intEq g.1 (int g.2.1))
      let proof ← here (mkExpectedTypeHint proof (.forallE `h when_ type .default))
      modify fun s => { s with open_ := s.open_.push (g, proof, tag j) }
    if late then modify fun s => { s with taken := s.taken.set! i (left.foldl (·.insert ·) taken) }

/-- Use the facts that need to know whether a number is a constant, if this is known. -/
def settleOpen : PlaceM Unit := do
  let waiting := (← get).open_
  modify fun s => { s with open_ := #[] }
  let mut known : Array ((Expr × Int) × Option (Bool × Expr)) := #[]
  for (g@(e, k, v), proof, tag) in waiting do
    if !(known.any (·.1 == (e, k))) then
      let st ← get
      let is := intEq e (int k)
      let r ← here do
        let (is', _) := (outside (st.atoms[·]?) is).run #[]
        if let some h ← entails? (near st is) is' then return some (true, st.plain h)
        if let some h ← entails? (near st is) (mkNot is') then return some (false, st.plain h)
        return none
      known := known.push ((e, k), r)
    match (known.find? (·.1 == (e, k))).bind (·.2) with
    | none => modify fun s => { s with open_ := s.open_.push (g, proof, tag) }
    | some (now, h) => if now == v then
        let p := mkApp proof h
        addFact (← here (instantiateMVars =<< inferType p)) p (some tag)

/-- Leave out the guesses that turned out to be wrong. -/
def Place.without (st : Place) (dead : Std.HashSet FVarId) : Place :=
  let left := (st.facts.zip st.tags).filter fun (_, tag) => !tag.any fun t => dead.contains t.hyp
  { st with facts := left.map (·.1), tags := left.map (·.2), open_ := st.open_.filter fun (_, _, t) => !dead.contains t.hyp }

/-- Note which guesses the facts here depend on. -/
def updateUses : PlaceM Unit := do
  let mut uses := {}
  let st ← get
  let mut own : Std.HashMap FVarId FVarId := {}
  for (h, tag) in st.facts.zip st.tags do if let some t := tag then own := own.insert h.fvarId! t.hyp
  -- What each of the facts here is proved from.
  let mut from_ : Std.HashMap FVarId (Array FVarId) := {}
  let all (p : Expr) (from_ : Std.HashMap FVarId (Array FVarId)) : Array FVarId :=
    (collectFVars {} p).fvarIds.flatMap fun x => from_.getD x #[x]
  for d in st.defs do
    if let .fact h _ p := d then
      let xs := all p from_
      from_ := from_.insert h.fvarId! xs
      let hyp := own.get? h.fvarId!
      for x in xs do if some x != hyp then uses := uses.insert x
  for (_, _, p) in st.flags do uses := (all p from_).foldl (·.insert ·) uses
  if let some p := st.no then uses := (all p from_).foldl (·.insert ·) uses
  modify fun s => { s with uses }

/-- Work out what is known here. -/
def prepare : PlaceM Unit := do
  let mut allowed : Std.HashSet FVarId := {}
  let mut vars : CollectFVars.State := {}
  for item in (← get).items do
    if let .cond c _ _ h := item then
      if h.isFVar then allowed := allowed.insert h.fvarId!
      vars := collectFVars vars c
  for (type, h) in (← get).given do
    allowed := allowed.insert h.fvarId!
    vars := collectFVars vars type
  for set in (← get).sets do
    let dead ← set.dead.get
    for (h, j) in (← set.hyps.get).zipIdx do unless dead.contains j do allowed := allowed.insert h.fvarId!
    for e in set.vals do vars := collectFVars vars e
  allowed := vars.fvarIds.foldl (·.insert ·) allowed
  modify fun s => { s with allowed }
  if !(← get).ready then
    modify fun s => { s with ready := true }
    for item in (← get).items do
      if let .cond c _ v h := item then addFlags (if v then c else mkNot c) h
    takeFacts false
    for (p, h) in (← get).given do addCondition p h
    for item in (← get).items do
      if let .cond c _ v h := item then addCondition (if v then c else mkNot c) h
    takeFacts true
    let later := (← get).later
    modify fun s => { s with later := #[] }
    for (p, h) in later do addCondition p h
    settleOpen
    -- Two conditions that say the opposite.
    let flags := (← get).flags
    for (b, v, h) in flags do
      if (← get).no.isSome then break
      if let some (_, _, k) := flags.find? fun (b', v', _) => b' == b && v' != v then
        let no ← here (mkAppM ``two_flags (if v then #[h, k] else #[k, h]))
        modify fun s => { s with no := some no }
  else
    let sets := (← get).sets
    let mut more := false
    for h : i in [0:sets.size] do
      let (dead, extra) := (← sets[i].dead.get, ← sets[i].extra.get)
      for j in [0:(← sets[i].cands.get).size] do
        if !dead.contains j && !extra.contains j && !(← get).taken[i]!.contains j then more := true
    if more then
      takeFacts false
      takeFacts true
      settleOpen
where
  addFlags (p h : Expr) : PlaceM Unit := do
    if aboutFlag p then addCondition p h

/-- A proof of `False` at this place, if it cannot be reached. -/
def refuted? : PlaceM (Option Expr) := do
  let st ← get
  let last := st.items.findSomeRev? fun | .cond c .. => some c | _ => none
  here do
    fewest st (last.getD (mkConst ``False)) refute?

/-- Prove what a call returned, or a rule, as `b = true`. -/
partial def holds? (b : Expr) : PlaceM (Option Expr) := do
  if let some (v, h) ← flag? b then return if v then some h else none
  if b.isAppOfArity ``decide 2 then
    let p := b.getArg! 0
    let some h ← true? p | return none
    return some (← here (mkAppOptM ``decide_eq_true #[p, b.getArg! 1, h]))
  return none
where
  true? (p : Expr) : PlaceM (Option Expr) := do
    for i in (← get).items do
      if let .cond c _ v h := i then if (if v then c else mkNot c) == p then return some h
    if let (``And, #[a, b]) := p.getAppFnArgs then
      let (some h, some k) := (← true? a, ← true? b) | return none
      return some (mkApp4 (mkConst ``And.intro) a b h k)
    if let some (t, a, b) := p.eq? then
      if a == b then return some (← here (mkEqRefl a))
      if t.isConstOf ``Bool && b.isConstOf ``Bool.true then return ← holds? a
    unless compares p do return none
    let (p', same) ← clean p
    addRanges p'
    let st ← get
    let some h ← here (follows? st p') | return none
    return some (← here (if p' == p then pure h else mkEqMPR same h))

/-- Prove `c` for these values. -/
def cand? (c : Cand) (vals vars : Array Expr) : PlaceM (Option Expr) := do
  let type ← here (c.says vals vars)
  let mut goal := type
  let mut flagOn : Option Expr := none
  if let some (i, v) := c.guard.flag then
    match ← flag? vals[i]! with
    | some (now, h) =>
      if now != v then
        return some (← here (mkAppOptM (if now then ``off_true else ``off_false) #[vals[i]!, goal.bindingBody!, h]))
      flagOn := some h
    | none => pure ()
    goal := goal.bindingBody!
  let prove (goal : Expr) : PlaceM (Option Expr) := do
    match c.kind with
    | .le .. => let st ← get; here (follows? st goal)
    | .holds a => holds? vals[a]!
    | .same i j =>
      if vars[i]! == vars[j]! then return some (← here (mkEqRefl vars[i]!))
      let some (t, _, _) := goal.eq? | return none
      unless isNum t do return none
      let (g, same) ← clean goal
      let st ← get
      let some h ← here (follows? st g) | return none
      return some (← here (mkEqMPR same h))
  let onNumber : PlaceM (Option Expr) := do
    let some (i, k, v) := c.guard.num | prove goal
    let (dom, rest) := (goal.bindingDomain!, goal.bindingBody!)
    let saved ← get
    let id ← mkFreshFVarId
    modify fun s => { s with lctx := s.lctx.mkLocalDecl id `on dom }
    addFact dom (.fvar id)
    for (g, p, tag) in saved.open_ do
      if g == (vals[i]!, k, v) then
        let p := mkApp p (.fvar id)
        addFact (← here (instantiateMVars =<< inferType p)) p (some tag)
    let r ← prove rest
    let r ← r.mapM fun p => do
      let p ← close p
      here (mkLambdaFVars #[.fvar id] p)
    set saved
    return r
  let some p ← onNumber | return none
  if c.guard.flag.isSome then return some (.lam `h type.bindingDomain! p .default)
  return some p

/-! ### Searching -/

/-- Something to prove at a place. `fail` says what to do if there is no proof. -/
structure Job where
  name : String
  place : IO.Ref Place
  run : PlaceM (Option Expr)
  type : MetaM Expr
  fail : MetaM Unit
  needed : MetaM Bool
  proof : IO.Ref (Option Expr)

def nth (xs : Array α) (i : Nat) : MetaM α := match xs[i]? with
  | some x => return x
  | none => throwError "no such number"

/-- What the proof of one function shares. -/
structure Session where
  f : Expr
  calls : IO.Ref (Array Call)
  jobs : IO.Ref (Array Job)
  dead : IO.Ref (Std.HashSet FVarId)
  /-- What to do when a proof uses a fact for the first time. -/
  demand : IO.Ref (Std.HashMap FVarId (MetaM Unit))
  /-- What is known everywhere. -/
  base : IO.Ref (Array Facts)
  given : IO.Ref (Array (Expr × Expr))
  /-- What is true before every pass of the loop around a call. -/
  around : IO.Ref (Std.HashMap Nat Facts)

def newSession (f : Expr) : MetaM Session := return ⟨f, ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef {}, ← IO.mkRef {}, ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef {}⟩

def newPlace (items : Array Item) (sets : Array Facts) (given : Array (Expr × Expr) := #[]) : MetaM (IO.Ref Place) := do
  IO.mkRef { items, sets, given, lctx := ← getLCtx }

/-- The facts that a call adds. -/
def Call.sets (c : Call) : Array Facts := #[c.ownSays] ++ (match c.other with | some (_, _, s) => #[s] | none => #[])

def setsOf (ses : Session) (items : Array Item) : MetaM (Array Facts) := do
  let calls ← ses.calls.get
  return items.flatMap fun | .call id => (calls[id]?.map (·.sets)).getD #[] | _ => #[]

def Session.uses (ses : Session) (proof : Expr) : MetaM (Array FVarId) := do
  let demand ← ses.demand.get
  return (collectFVars {} proof).fvarIds.filter demand.contains

def Session.valid (ses : Session) (proof : Expr) : MetaM Bool := do
  let dead ← ses.dead.get
  return !(collectFVars {} proof).fvarIds.any dead.contains

/-- Give up a fact, and try a weaker one instead. -/
def Session.kill (ses : Session) (facts : Facts) (j : Nat) (limits : Array Int) (demand : Nat → MetaM Unit) : MetaM Unit := do
  let hyp := (← facts.hyps.get)[j]!
  if (← ses.dead.get).contains hyp.fvarId! then return
  ses.dead.modify (·.insert hyp.fvarId!)
  facts.dead.modify (·.insert j)
  let cands ← facts.cands.get
  let c := cands[j]!
  -- It can still be true for some values of flags.
  let some' := facts.guards.filter fun g => g != c.guard && g.implies c.guard && (c.guard.flag.isSome || c.guard.num.isSome || g.flag.isNone || g.num.isNone)
  for c in (c.weaker? limits).toArray ++ some'.map ({ c with guard := · }) do
    unless (← facts.cands.get).contains c do
      let id ← mkFreshFVarId
      let k := (← facts.cands.get).size
      facts.cands.modify (·.push c)
      facts.hyps.modify (·.push (.fvar id))
      ses.demand.modify (·.insert id (demand k))
  facts.again j cands.size

def runJob (ses : Session) (job : Job) : MetaM Bool := do
  let dead ← ses.dead.get
  let mut now ← job.place.get
  let reset := now.uses.toList.any dead.contains
  if reset then
    now := { items := now.items, sets := now.sets, given := now.given, lctx := ← getLCtx }
  else now := now.without dead
  let (r, st) ← StateRefT'.run (do
    prepare
    let r ← prove
    updateUses
    return r) now
  job.place.set st
  job.proof.set r
  return r.isSome
where
  prove : PlaceM (Option Expr) := do
    if let some p ← once then return p
    -- What the flags say can be enough for each value of one of them.
    for b in ← openFlags do
      let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)
      if let some yes ← inCase b type true then
        if let some no ← inCase b (mkNot type) false then
          return some (mkAppN (mkConst ``either) #[b, ← job.type, yes, no])
    return none
  once : PlaceM (Option Expr) := do
    if let some no := (← get).no then
      return some (← close (← here (mkFalseElim (← job.type) no)))
    let some p ← job.run | return none
    return some (← close p)
  inCase (b type : Expr) (v : Bool) : MetaM (Option Expr) := withLocalDeclD `flag type fun h => do
    let place ← job.place.get
    let dec ← mkAppM ``instDecidableEqBool #[b, mkConst ``Bool.true]
    let now : Place := { items := place.items.push (.cond (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)) dec v h), sets := place.sets, given := place.given, lctx := ← getLCtx }
    let (r, _) ← StateRefT'.run (do prepare; once) now
    r.mapM fun p => mkLambdaFVars #[h] p
  /-- The flags that facts depend on, and whose value is not known. -/
  openFlags : PlaceM (Array Expr) := do
    let mut out := #[]
    for set in (← get).sets do
      let dead ← set.dead.get
      for (c, j) in (← set.cands.get).zipIdx do
        if let some (k, _) := c.guard.flag then
          let b := set.vals[k]!
          if !dead.contains j && !out.contains b && (← flag? b).isNone then out := out.push b
    return out

/-- The names of what one place of the code can be reached with. -/
def addJob (ses : Session) (name : String) (place : IO.Ref Place) (type : MetaM Expr) (run : PlaceM (Option Expr)) (fail : MetaM Unit) (needed : MetaM Bool := return true) :
    MetaM (IO.Ref (Option Expr)) := do
  let proof ← IO.mkRef none
  ses.jobs.modify (·.push { name, place, run, type, fail, needed, proof })
  return proof

/-- Prove everything, and everything that the proofs need. `more` does the same for what is called. -/
partial def Session.settle (ses : Session) (more : MetaM Bool) : MetaM Unit := do
  let mut again := true
  let mut count := 0
  while again do
    again := false
    let mut i := 0
    while i < (← ses.jobs.get).size do
      let job ← nth (← ses.jobs.get) i
      i := i + 1
      unless ← job.needed do continue
      if let some p ← job.proof.get then if ← ses.valid p then continue
      checkSystem "loops"
      count := count + 1
      if count > 2500 then throwError "too many guesses"
      if ← runJob ses job then
        let some p ← job.proof.get | continue
        for x in ← ses.uses p do
          if let some act := (← ses.demand.get)[x]? then
            ses.demand.modify (·.insert x (return ()))
            wanted.modify (·.insert x)
            act
      else
        job.fail
        again := true
    unless again do again ← more

/-! ### Following the code -/

structure Walk where
  ses : Session
  /-- `wrap items body` is the list of all examples for `body` after `items`. -/
  wrap : Array Item → Expr → MetaM Expr
  limit : Int

/-- `body`, a list, if all of `items` happen in an example, and otherwise the empty list. -/
def wrapItems (ses : Session) (items : Array Item) (body : Expr) : MetaM Expr := do
  let mut body := body
  let calls ← ses.calls.get
  for item in items.reverse do
    let type ← inferType body
    let nil := mkApp (mkConst ``List.nil [0]) type.appArg!
    match item with
    | .cond _ dec v _ =>
      let c := (← inferType dec).appArg!
      body := mkApp5 (mkConst ``ite [1]) type c dec (if v then body else nil) (if v then nil else body)
    | .call id =>
      let c ← nth calls id
      let results ← c.fn.read "done" (c.call.replaceFVar ses.f (toExpr exampleFuel))
      body ← eachIn results (← mkLambdaFVars #[c.r] body)
  return body

/-- The numbers of examples so far. The proof of what a call returns often starts again,
because a caller needs more of it. -/
initialize rowsSeen : IO.Ref (Std.HashMap Expr (Array (Array (Array Int)))) ← IO.mkRef {}

def rowsOf (e : Expr) : MetaM (Array (Array (Array Int))) := do
  let e ← instantiateMVars e
  if let some rows := (← rowsSeen.get)[e]? then return rows
  let r ← evalRows e
  let rows := (r.map fun t => (t.map List.toArray).toArray).toArray
  rowsSeen.modify (·.insert e rows)
  return rows

def numbersOf (cols : Array Col) (more : Array Expr := #[]) : MetaM Expr := do
  let bit (b : Expr) : Expr := mkApp4 (mkConst ``cond [1]) (mkConst ``Int) b (int 1) (int 0)
  return listLit (mkConst ``Int) ((cols.map fun c => if c.flag then bit c.e else c.e) ++ more.map bit)

def intList : Expr := listOf (mkConst ``Int)

def distinct (rows : Array (Array Int)) : Array (Array Int) := Id.run do
  let mut seen : Std.HashSet (Array Int) := {}
  let mut out := #[]
  for r in rows do
    unless seen.contains r do
      seen := seen.insert r
      out := out.push r
  return out

def freshFacts [Inhabited α] (ses : Session) (cands : Array Cand) (vals vars : Array Expr) (demand : Facts → Nat → MetaM Unit) (k : Facts → MetaM α)
    (sure : Array (Option Nat × Option Nat × Int) := #[]) (guards : Array Guard := #[]) (near : Array (Array Bool) := #[]) : MetaM α := do
  let types ← cands.mapM (·.says vals vars)
  withLocalDeclsDND (types.map fun t => (`known, t)) fun hyps => do
    let facts : Facts := ⟨vals, vars, ← IO.mkRef cands, ← IO.mkRef hyps, ← IO.mkRef {}, ← IO.mkRef {}, sure, guards, near⟩
    facts.reduce
    for h : i in [0:hyps.size] do ses.demand.modify (·.insert hyps[i].fvarId! (demand facts i))
    k facts

def widest : Array Int := #[-9223372036854775808, -1, 0, 1, 9223372036854775807]

/-- Learn from examples what may be true of the results of some calls. -/
def newContract (w : Walk) (calls : Array Expr) (fns : Array Fn) (items : Array Item) : MetaM (Option (Contract × Array Cand)) := do
  let f := w.ses.f
  let mut args : Array Expr := #[]
  for c in calls do
    for a in c.getAppArgs do
      if a != f && a.hasFVar && !(args.any (· == a)) then args := args.push a
  let types ← args.mapM fun a => do instantiateMVars (← inferType a)
  let A ← product types
  let samples ← w.wrap items (listLit A #[← tuple args])
  let samples := mkApp3 (mkConst ``someOf) A (toExpr 3000) samples
  withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"x{i}", t)) fun xs => do
    let general := calls.map fun c => mkAppN c.getAppFn (c.getAppArgs.map fun a => match args.idxOf? a with | some i => xs[i]! | none => a)
    let preCols ← colsOf xs true
    let results := fns.map (·.returned)
    withLocalDeclsDND (results.flatten.mapIdx fun i t => (Name.mkSimple s!"r{i}", t)) fun rs => do
      let own ← colsOf rs false
      let cols := preCols ++ own
      let vars := xs ++ rs
      -- Which variables have the same type and could be equal.
      let first := fns[0]!.returned.size
      let mut pairs := #[]
      let mut same := #[]
      if fns.size == 2 then
        for i in [0:first] do
          for j in [first:rs.size] do
            if ← isDefEq (← inferType rs[i]!) (← inferType rs[j]!) then
              if let some d ← synthInstance? (← mkAppM ``Decidable #[← mkEq rs[i]! rs[j]!]) then
                same := same.push (← mkAppOptM ``decide #[← mkEq rs[i]! rs[j]!, d])
                pairs := pairs.push (xs.size + i, xs.size + j)
      let mut body := listLit intList #[← numbersOf cols same]
      body := listLit (listOf intList) #[body]
      let mut at_ := rs.size
      for (fn, c) in (fns.zip general).reverse do
        let mine := rs[at_ - fn.returned.size:at_].toArray
        at_ := at_ - fn.returned.size
        let results ← fn.read "done" (c.replaceFVar f (toExpr exampleFuel))
        body ← eachIn results (← withLocalDeclD `r (← product fn.returned) fun r => do
          mkLambdaFVars #[r] (body.replaceFVars mine (← fields mine.size r)))
      let rows ← rowsOf <| ← eachIn samples <| ← withLocalDeclD `a A fun a => do
        mkLambdaFVars #[a] (body.replaceFVars xs (← fields xs.size a))
      let rows := distinct (rows.flatten)
      if rows.isEmpty then return none
      let limits := widest.push w.limit
      let isResult (i : Nat) := i ≥ preCols.size
      let pre := guess preCols #[{}] limits #[] rows fun _ _ => true
      let mut guards := #[({} : Guard)]
      for i in [0:cols.size] do
        if isResult i && cols[i]!.flag then guards := guards ++ #[{ flag := some (i, true) }, { flag := some (i, false) }]
      -- The numbers of the second call start here.
      let second := preCols.size + (← colsOf rs[:first].toArray false).size
      let mut cands := #[]
      if fns.size == 1 then
        for i in [0:cols.size] do
          if isResult i && cols[i]!.flag && rows.all (·[i]! == 1) then cands := cands.push { kind := .holds i }
        cands := cands ++ guess cols guards limits #[] rows fun a b => a.any isResult || b.any isResult
      else
        let mut equal := #[]
        for h : i in [0:pairs.size] do
          if rows.all (·[cols.size + i]! == 1) then
            if equal.any fun (_, y) => y == pairs[i].2 then continue
            equal := equal.push pairs[i]
            cands := cands.push { kind := .same pairs[i].1 pairs[i].2 }
        cands := cands ++ (guess cols guards limits #[] rows fun a b => match a, b with
          | some a, some b => isResult a && isResult b && (decide (a < second) != decide (b < second))
          | _, _ => false).filter fun c => match c.kind with
            | .le (some a) (some b) _ => !equal.any fun (x, y) =>
                (cols[a]!.e.containsFVar vars[x]!.fvarId! && cols[b]!.e.containsFVar vars[y]!.fvarId!) || (cols[b]!.e.containsFVar vars[x]!.fvarId! && cols[a]!.e.containsFVar vars[y]!.fvarId!)
            | _ => true
        if cands.isEmpty then return none
      let callsFn ← mkLambdaFVars (xs.push f) (← sideBySide general)
      let abs (e : Expr) (zs : Array Expr) : MetaM Expr := mkLambdaFVars zs e
      let ct : Contract := ⟨args, types, callsFn, fns, samples, ← IO.mkRef pre, ← IO.mkRef {},
        ← preCols.mapM fun c => do return { c with e := ← abs c.e xs }, ← cols.mapM (abs ·.e vars), limits, ← IO.mkRef none⟩
      return some (ct, cands)

/-- The value of a condition that is already known, with a proof of it or its opposite. -/
def knownCondition? (c dec : Expr) (items : Array Item) : MetaM (Option (Bool × Expr)) := do
  unless c.hasFVar || c.hasMVar do
    match (← withAtLeastTransparency .default (whnf dec)).getAppFnArgs with
    | (``Decidable.isTrue, #[_, h]) => return some (true, h)
    | (``Decidable.isFalse, #[_, h]) => return some (false, h)
    | _ => pure ()
  for i in items do
    if let .cond c' _ v h := i then
      if c' == c then return some (v, h)
      if v && c' == mkNot c then return some (false, h)
      if v && c == mkNot c' then return some (false, ← mkAppM ``not_intro_ #[h])
      if !v && c == mkNot c' then return some (true, h)
  return none

partial def walk [Inhabited α] (w : Walk) (n : Nat) (e : Expr) (items : Array Item) (leaves : Array Leaf)
    (k : Node → Array Leaf → MetaM α) : MetaM α := do
  if leaves.size > 200 then throwError "too many ways through the code"
  let parts ← (besides n e).mapM fun p => do RuleLoop.reduce (← openParts (← RuleLoop.reduce p).1)
  let e ← sideBySide (parts.map (·.1))
  let stuck := parts.findSome? fun (_, s) => s.bind fun s => if lastName (s.getAppFn.constName?.getD .anonymous) == "run" then none else some s
  let some s := stuck | k (.leaf leaves.size e) (leaves.push ⟨items, besides n e⟩)
  if let (``ite, #[_, c, dec, a, b]) := s.getAppFnArgs then
    let c' ← openParts c
    if let some (v, h) ← knownCondition? c' dec items then
      return ← walk w n (put e s (if v then a else b)) items leaves fun rest leaves => k (.known e s v h rest) leaves
    withLocalDeclD `yes c' fun hy => withLocalDeclD `no (mkNot c') fun hn => do
      walk w n (put e s a) (items.push (.cond c' dec true hy)) leaves fun yes leaves => do
        walk w n (put e s b) (items.push (.cond c' dec false hn)) leaves fun no leaves => do
          k (.ite e s hy hn yes no) leaves
  else
    unless lastName (s.getAppFn.constName?.getD .anonymous) == "implementation" && s.appArg! == w.ses.f do throwError "cannot follow {s}"
    let fn ← fnOf s
    let R ← product fn.returned
    let some (own, cands) ← newContract w #[s] #[fn] items | throwError "no example gets to {s}"
    let before ← w.ses.calls.get
    -- If the arguments of a call already say what it returns, it is not worth comparing with another one.
    let first := own.preCols.size
    let sure := (← growing.get) && fn.returned.size == 1 && cands.any fun c => c.guard == {} && match c.kind with
      | .holds _ => true
      | .le (some a) (some b) k => a == first && b < first && cands.contains { kind := .le (some b) (some a) (-k) }
      | _ => false
    let pair? ← (if sure then #[] else items.reverse).findSomeM? fun
      | .call i => do
        let c ← nth before i
        let r ← newContract w #[c.call, s] #[c.fn, fn] items
        return r.map (i, ·)
      | _ => return none
    withLocalDeclD `r R fun r => do
      let rs ← fields fn.returned.size r
      let does := mkApp3 (mkConst ``Ends) (← inferType s) (← mkLambdaFVars #[w.ses.f] s) (fn.done rs)
      withLocalDeclD `ends does fun ends => do
        let numbers (ct : Contract) (rs : Array Expr) := ct.cols.map (·.beta (ct.args ++ rs))
        freshFacts w.ses cands (numbers own rs) (own.args ++ rs) (fun _ _ => return ()) fun ownSays => do
          let go (other : Option (Nat × Contract × Facts)) : MetaM α := do
            -- Use the results of the other call where they are the same.
            let mut casts := #[]
            if let some (_, _, facts) := other then
              for (c, h) in (← facts.cands.get).zip (← facts.hyps.get) do
                if let .same i j := c.kind then casts := casts.push (h, facts.vars[j]!, facts.vars[i]!)
            let id := (← w.ses.calls.get).size
            w.ses.calls.modify (·.push ⟨id, s, fn, R, r, ends, items, own, ownSays, other⟩)
            let mut next ← openParts (put e s (fn.done rs))
            next ← sideBySide (← (besides n next).mapM fun p => do openParts (← RuleLoop.reduce p).1)
            for (_, a, b) in casts do next := put next a b
            walk w n next (items.push (.call id)) leaves fun rest leaves => k (.call e id (casts.map fun (h, a, _) => (h, a)) rest) leaves
          match pair? with
          | none => go none
          | some (i, ct, cands) =>
            let c ← nth before i
            let first ← fields c.fn.returned.size c.r
            let all := first ++ rs
            freshFacts w.ses cands (numbers ct all) (ct.args ++ all) (fun _ _ => return ()) fun facts => go (some (i, ct, facts))

/-! ### What gets smaller -/

/-- One side of a difference: a constant or a number that depends on the state. -/
inductive Side where
  | col (i : Nat)
  | const (k : Int)
  deriving BEq, Inhabited

/-- `x - y`, where `x` can depend on a flag. -/
structure Rank where
  flag : Option Nat := none
  x : Side
  x' : Side
  y : Side
  deriving BEq, Inhabited

def Side.at (s : Side) (row : Array Int) : Int := match s with | .col i => row[i]! | .const k => k
def Rank.at (r : Rank) (row : Array Int) : Int :=
  let x := match r.flag with | some i => if row[i]! == 1 then r.x else r.x' | none => r.x
  max 0 (x.at row - r.y.at row + 1)
def Side.expr (s : Side) (vals : Array Expr) : Expr := match s with | .col i => vals[i]! | .const k => int k
def rankOf (x y : Expr) : Expr := mkApp (mkConst ``Int.toNat) (mkIntAdd (mkIntSub x y) (int 1))
def Rank.expr (r : Rank) (vals : Array Expr) : Expr :=
  let x := match r.flag with
    | some i => mkApp4 (mkConst ``cond [1]) (mkConst ``Int) vals[i]! (r.x.expr vals) (r.x'.expr vals)
    | none => r.x.expr vals
  rankOf x (r.y.expr vals)

/-- Which numbers and constants one condition speaks about. -/
abbrev Together := Array (Array Nat × Array Int)

/-- The numbers and constants that the comparisons in `e` are about. -/
partial def comparisons (e : Expr) : Array (Array Expr) := match e.getAppFnArgs with
  | (``And, #[a, b]) | (``Or, #[a, b]) => comparisons a ++ comparisons b
  | (``Not, #[a]) => comparisons a
  | (``Eq, #[_, a, b]) | (``Ne, #[_, a, b]) | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) =>
    #[terms a ++ terms b]
  | _ => #[]
where
  terms (e : Expr) : Array Expr := match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) => terms a ++ terms b
    | (``BitVec.toInt, #[_, x]) => match x.getAppFnArgs with
      | (``BitVec.ofInt, #[_, y]) => terms y
      | _ => #[e]
    | _ => #[e]

def togetherIn (conds : Array Expr) (cols : Array Col) : Together :=
  conds.flatMap fun c => (comparisons c).map fun ts =>
    ((Array.range cols.size).filter fun i => ts.contains cols[i]!.e, ts.filterMap number?)

/-- Which numbers the code compares, or uses to calculate each other, in at most two steps. -/
def relatedIn (conds : Array Expr) (assigned : Array (Expr × Expr)) (cols : Array Col) : Array (Array Bool) := Id.run do
  let n := cols.size
  let within (ts : Array Expr) : Array Nat := (Array.range n).filter fun i =>
    let c := cols[i]!
    if c.sum then (comparisons.terms c.e).all ts.contains else ts.contains c.e
  let mut near := Array.replicate n (Array.replicate n false)
  for i in [0:n] do near := near.modify i (·.set! i true)
  let mut groups := conds.flatMap fun c => (comparisons c).map within
  for (v, e) in assigned do
    let own := (Array.range n).filter fun i => !cols[i]!.sum && cols[i]!.e.containsFVar v.fvarId!
    let from_ := if own.any fun i => cols[i]!.e != v then
        (Array.range n).filter fun i => (e.find? fun x => x == cols[i]!.e || cols[i]!.e.isAppOf ``Nat.cast && x.isFVar && cols[i]!.e.containsFVar x.fvarId!).isSome
      else within (comparisons.terms e)
    groups := groups.push (own ++ from_)
  for g in groups do for i in g do for j in g do near := near.modify i (·.set! j true)
  let one := near
  for i in [0:n] do for j in [0:n] do if one[i]![j]! then for k in [0:n] do if one[j]![k]! then near := near.modify i (·.set! k true)
  return near

/-- Whether the code compares these two numbers. -/
def Rank.compared (together : Together) (r : Rank) : Bool :=
  let one (x y : Side) := together.any fun (cs, ks) =>
    let has : Side → Bool | .col i => cs.contains i | .const k => ks.contains k
    has x && has y
  match r.flag, r.x with
  | some _, .const _ => true
  | _, _ => one r.x r.y || (r.flag.isSome && one r.x' r.y)

/-- Numbers of which the first one that changes gets smaller in all these passes. -/
def chooseRanks (together : Together) (cols : Array Col) (consts : Array Int) (banned : Array Rank) (passes : Array (Array Int × Array Int)) : Option (Array Rank) := Id.run do
  let nums := (Array.range cols.size).filter fun i => !cols[i]!.flag && !cols[i]!.sum
  let flags := (Array.range cols.size).filter fun i => cols[i]!.flag
  let sides := nums.map Side.col ++ consts.map Side.const
  let mut all : Array Rank := #[]
  for x in sides do
    for y in sides do
      if x == y || (x matches .const _) && (y matches .const _) then continue
      if let .const _ := x then if let .const 0 := y then continue
      all := all.push { x, x' := x, y }
  for i in flags do
    all := all ++ #[{ flag := some i, x := .const 1, x' := .const 0, y := .const 0 }, { flag := some i, x := .const 0, x' := .const 1, y := .const 0 }]
  for i in flags do
    for a in nums do
      for b in nums do
        if a != b && !cols[a]!.fixed && !cols[b]!.fixed then all := all.push { flag := some i, x := .col a, x' := .col b, y := .const 0 }
  all := all.filter (!banned.contains ·)
  let likely := all.map fun r => (r, r.compared together)
  -- Without an example, a number that the code compares is likely.
  if passes.isEmpty then return (likely.find? (·.2)).map fun (r, _) => #[r]
  let mut left := passes
  let mut out := #[]
  for _ in [0:6] do
    if left.isEmpty then return some out
    let mut best : Option (Nat × Rank × Bool) := none
    for (r, compared) in likely do
      if !compared && best.any (·.2.2) then continue
      let mut good := 0
      let mut ok := true
      for (a, b) in left do
        let (x, y) := (r.at a, r.at b)
        if y > x then ok := false; break
        if y < x then good := good + 1
      if ok && good > 0 && best.all (fun (n, b, c) => n < good || (compared && !c) || (n == good && larger r b)) then best := some (good, r, compared)
    let some (_, r, _) := best | return none
    out := out.push r
    left := left.filter fun (a, b) => !(r.at b < r.at a)
  return if left.isEmpty then some out else none
where
  /-- A constant can be too small for what the examples do not show. -/
  larger (a b : Rank) : Bool := match a.x, b.x with | .const m, .const n => a.y == b.y && m > n | _, _ => false

/-! ### Putting the proof together -/

def lamF (ses : Session) (e : Expr) : MetaM Expr := mkLambdaFVars #[ses.f] e

/-- The parts of a proof `h` of `conj props`. -/
def partsOf (props : Array Expr) (h : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut h := h
  for i in [0:props.size] do
    if i + 1 == props.size then out := out.push h
    else
      let (a, b) := (props[i]!, conj props[i+1:].toArray)
      out := out.push (mkApp3 (mkConst ``And.left) a b h)
      h := mkApp3 (mkConst ``And.right) a b h
  return out

def allOf (props proofs : Array Expr) : Expr := Id.run do
  if props.isEmpty then return mkConst ``True.intro
  let mut out := proofs.back!
  for i in (List.range (props.size - 1)).reverse do
    out := mkApp4 (mkConst ``And.intro) props[i]! (conj props[i+1:].toArray) proofs[i]! out
  return out

/-- What the theorem of a contract needs at a call. -/
structure Needs where
  call : Nat
  other : Bool
  pre : Nat
  proof : IO.Ref (Option Expr)

/-- The theorem of a contract for the arguments of a call. -/
def applyContract (ct : Contract) (needs : Array Needs) (call : Nat) (other : Bool) : MetaM Expr := do
  let some (pres, _, thm) ← ct.proved.get | throwError "no theorem"
  let proofs ← pres.mapM fun p => do
    let some n := needs.find? fun n => n.call == call && n.other == other && n.pre == p | throwError "a missing need"
    let some h ← n.proof.get | throwError "a need without a proof"
    return h
  return mkAppN thm (ct.args ++ proofs)

partial def assemble (ses : Session) (needs : Array Needs) (V P : Expr) (leaf : Nat → MetaM Expr) (node : Node) : MetaM Expr := do
  let goal (e : Expr) : MetaM Expr := return mkApp3 (mkConst ``Goal) V P (← lamF ses e)
  let swap (e s : Expr) (v : Bool) (h rest : Expr) : MetaM Expr := do
    let #[α, c, dec, a, b] := s.getAppArgs | throwError "no condition"
    let to := if v then a else b
    let around ← withLocalDeclD `z α fun z => mkLambdaFVars #[z, ses.f] (put e s z)
    let same := mkAppN (mkConst (if v then ``if_pos else ``if_neg) [1]) #[c, dec, h, α, a, b]
    return mkAppN (mkConst ``Goal.swap) #[α, V, P, ← lamF ses s, ← lamF ses to, around, ← lamF ses same, rest]
  match node with
  | .leaf i _ => leaf i
  | .known e s v h rest => swap e s v h (← assemble ses needs V P leaf rest)
  | .ite e s hy hn yes no =>
    let #[_, c, dec, _, _] := s.getAppArgs | throwError "no condition"
    let yes ← mkLambdaFVars #[hy] (← swap e s true hy (← assemble ses needs V P leaf yes))
    let no ← mkLambdaFVars #[hn] (← swap e s false hn (← assemble ses needs V P leaf no))
    return mkAppN (mkConst ``dite [0]) #[← goal e, c, dec, yes, no]
  | .call e id casts rest =>
    let calls ← ses.calls.get
    let c ← nth calls id
    let mut proof ← assemble ses needs V P leaf rest
    let rs ← fields c.fn.returned.size c.r
    let done := c.fn.done rs
    let after ← openParts (put e c.call done)
    let mut code ← sideBySide (← (besides (besidesCount e V) after).mapM fun p => do openParts (← RuleLoop.reduce p).1)
    let mut steps := #[]
    for (h, a) in casts do
      let some (_, a', b) := (← inferType h).eq? | throwError "no equation"
      unless a' == a do throwError "another equation"
      steps := steps.push (h, a, b, code)
      code := put code a b
    for (h, a, _, before) in steps.reverse do
      let motive ← withLocalDeclD `z (← inferType a) fun z => do mkLambdaFVars #[z] (← goal (put before a z))
      proof ← mkEqMPR (← mkCongrArg motive h) proof
    let around ← withLocalDeclD `z (← inferType c.call) fun z => mkLambdaFVars #[z, ses.f] (put e c.call z)
    proof := mkAppN (mkConst ``Goal.call) #[← inferType c.call, V, P, ← lamF ses c.call, done, around, c.ends, proof]
    -- What the two calls say together.
    if let some (i, ct, facts) := c.other then
      if let some (_, wants, _) ← ct.proved.get then
        let first ← nth calls i
        let all := (← fields first.fn.returned.size first.r) ++ rs
        let h ← applyContract ct needs id true
        let (``Exists, #[R, p]) := (← whnfR (← instantiateMVars (← inferType h))).getAppFnArgs | throwError "no result"
        let (done, Q) ← withLocalDeclD `r R fun r => do
          let (``And, #[ends, q]) := (p.beta #[r]).getAppFnArgs | throwError "no result"
          return (← mkLambdaFVars #[r] ends.appArg!, ← mkLambdaFVars #[r] q)
        let V2 ← whnfR (← inferType (done.beta #[← tuple all]))
        let both ← mkAppM ``Ends.both #[first.ends, c.ends]
        let (n, m) := (first.fn.returned.size, c.fn.returned.size)
        let of ← withLocalDeclD `v V2 fun v => do
          let one ← first.fn.read "done" (← mkAppM ``Prod.fst #[v])
          let two ← c.fn.read "done" (← mkAppM ``Prod.snd #[v])
          mkLambdaFVars #[v] <| ← eachIn one <| ← withLocalDeclD `a (← product first.fn.returned) fun a => do
            mkLambdaFVars #[a] <| ← eachIn two <| ← withLocalDeclD `b (← product c.fn.returned) fun b => do
              mkLambdaFVars #[b] (listLit R #[← tuple ((← fields n a) ++ (← fields m b))])
        let back ← withLocalDeclD `r R fun r => do
          mkLambdaFVars #[r] (← mkExpectedTypeHint (← mkEqRefl (listLit R #[r])) (← mkEq (of.beta #[done.beta #[r]]) (listLit R #[r])))
        let r ← tuple all
        let (``Ends, #[_, x, _]) := (← inferType both).getAppFnArgs | throwError "no end"
        let says := mkAppN (mkConst ``about) #[V2, R, x, done, Q, of, back, r, both, h]
        proof ← useFacts facts wants says proof
    let h ← applyContract c.own needs id false
    let (``Exists, #[R, p]) := (← whnfR (← instantiateMVars (← inferType h))).getAppFnArgs | throwError "no result"
    let some (_, wants, _) ← c.own.proved.get | throwError "no theorem"
    let (``And, #[a, b]) := (p.beta #[c.r]).getAppFnArgs | throwError "no result"
    let elim ← withLocalDeclD `h (p.beta #[c.r]) fun h => do
      let proof ← useFacts c.ownSays wants (mkApp3 (mkConst ``And.right) a b h) proof
      let proof := proof.replaceFVar c.ends (mkApp3 (mkConst ``And.left) a b h)
      mkLambdaFVars #[c.r, h] proof
    return mkAppN (mkConst ``Exists.elim [1]) #[R, p, ← goal e, h, elim]
where
  besidesCount (e V : Expr) : Nat := if V.isAppOfArity ``Prod 2 && e.isAppOfArity ``Prod.mk 4 then 2 else 1
  /-- Use the parts of `says` for the facts with the numbers `wants`. -/
  useFacts (facts : Facts) (wants : Array Nat) (says proof : Expr) : MetaM Expr := do
    let (cands, hyps) := (← facts.cands.get, ← facts.hyps.get)
    let props ← wants.mapM fun j => cands[j]!.says facts.vals facts.vars
    withLocalDeclD `says (conj props) fun h => do
      let proof := proof.replaceFVars (wants.map (hyps[·]!)) (partsOf props h)
      return .app (← mkLambdaFVars #[h] proof) says

/-! ### Loops -/

/-- Prove something with a few tactics. -/
def proved (goal : Expr) (t : Syntax) : MetaM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← (Tactic.run m.mvarId! (Tactic.withoutRecover (evalTactic t))).run'
  unless rest.isEmpty do throwError "open goals for {goal}"
  instantiateMVars m

/-- The parts of the code that are a call of a generated `run`. -/
structure Part where
  fn : Fn
  /-- The inputs, with the fuel for calls in a pass, and the first state. -/
  inputs : Array Expr
  init : Array Expr
  run : Expr
  deriving Inhabited

def partOf (e : Expr) : MetaM Part := do
  let fn ← fnOf e
  let args := e.getAppArgs
  let n := fn.given.size
  return ⟨fn, args[:args.size - n - 1].toArray, args[args.size - n:].toArray, e.getAppFn⟩

/-- The variables of a loop that no pass changes. -/
def unchanged (ns : Name) (fn : Fn) : MetaM (Array Bool) := do
  let some body := ((← getEnv).find? (ns ++ `step)).bind (·.value?) | throwError "no pass"
  lambdaTelescope body fun xs body => do
    let n := fn.given.size
    let ss := xs[xs.size - n:].toArray
    let mut out := ss.map fun _ => true
    let next := fn.step ++ `next
    let found ← IO.mkRef (#[] : Array Expr)
    body.forEach' fun e => do
      if e.isAppOfArity next n then found.modify (·.push e); return false
      return true
    for e in ← found.get do out := out.mapIdx fun i b => b && e.getArg! i == ss[i]!
    return out

/-- The numbers that the code adds, if both of them can change. -/
def sumsIn (es : Array Expr) (cols : Array Col) : Array Expr := Id.run do
  let mut out := #[]
  for e in es do
    for x in argsFirst e #[] do
      let (``HAdd.hAdd, #[t, _, _, _, a, b]) := x.getAppFnArgs | continue
      unless t.isConstOf ``Int && !out.contains x && !out.contains (mkIntAdd b a) do continue
      if cols.any (·.e == a) && cols.any (·.e == b) then out := out.push (mkIntAdd a b)
  return out

/-- The constants that the code compares numbers with. -/
def comparedIn (conds : Array Expr) (cols : Array Col) : Array (Nat × Int) := Id.run do
  let mut out := #[]
  for c in conds do
    for x in (c.find? fun e => e.isAppOfArity ``Eq 3).toArray do
      let (a, b) := (x.getArg! 1, x.getArg! 2)
      let r := if let some k := number? b then (cols.findIdx? (·.e == a)).map (·, k)
        else if b.isAppOf ``List.nil then (cols.findIdx? fun c => (c.e.find? fun e => e.isAppOfArity ``List.length 2 && e.appArg! == a).isSome).map (·, 0)
        else none
      if let some r := r then unless out.contains r do out := out.push r
  return out

structure Wanted where
  /-- What has to hold for the results. -/
  cands : Array (Nat × Cand)
  vals : Array Expr → MetaM (Array Expr)
  vars : Array Expr → Array Expr
  /-- The number of one that is wrong. -/
  bad : IO.Ref (Array Nat)

def Wanted.props (q : Wanted) (rs : Array Expr) : MetaM (Array Expr) := do
  q.cands.mapM fun (_, c) => do c.says (← q.vals rs) (q.vars rs)

/-- Jobs for what has to hold at an end, and how to put the proofs together. -/
def Wanted.jobs (q : Wanted) (ses : Session) (place : IO.Ref Place) (rs : Array Expr) : MetaM (MetaM Expr) := do
  let vals ← q.vals rs
  let vars := q.vars rs
  let proofs ← q.cands.mapM fun (j, c) => do
    addJob ses s!"what is returned: {repr c}" place (c.says vals vars) (do
      let mut names := vals
      for i in usedBy c do names := names.set! i (← named vals[i]!)
      cand? c names vars) (do
        q.bad.modify (·.push j)
        throwError "a wrong guess about the results")
  return do
    let ps ← proofs.mapM fun p => do
      let some p ← p.get | throwError "no proof about the results"
      return p
    return allOf (← q.props rs) ps
where
  usedBy (c : Cand) : Array Nat := (match c.kind with
    | .le a b _ => a.toArray ++ b.toArray
    | _ => #[]) ++ (c.guard.num.map (·.1)).toArray

/-- Jobs that show that no input gets to a place. -/
def impossibleJob (ses : Session) (place : IO.Ref Place) : MetaM (IO.Ref (Option Expr)) :=
  addJob ses "a place that cannot be reached" place (return mkConst ``False) refuted? (throwError "the code may panic")

def natLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- The numbers `cols` before and after passes from states that are close to `states`. -/
def passRows (S next states : Expr) (ss : Array Expr) (merged : Array Expr → Array Expr) (cols : Array Col) (consts : List Int) (each : Nat) (wrap : Expr → MetaM Expr) :
    MetaM (Array (Array Int)) := do
  let numbers (vs : Array Expr) : MetaM Expr := return (← numbersOf cols).replaceFVars ss vs
  let some near ← synthInstance? (← mkAppM ``Near #[S]) | return #[]
  let body ← withLocalDeclD `s S fun s => do
    let body ← withLocalDeclD `t S fun t => do
      let t' := merged (← fields ss.size t)
      let after ← withLocalDeclD `u S fun u => do
        let row ← mkAppM ``List.append #[← numbers t', ← numbers (merged (← fields ss.size u))]
        mkLambdaFVars #[u] (listLit intList #[row])
      mkLambdaFVars #[t] (← eachIn (← mkAppM' next #[← tuple t']) after)
    mkLambdaFVars #[s] (← eachIn (mkAppN (mkConst ``nearTo) #[S, near, toExpr consts, toExpr each, s]) body)
  let rows ← rowsOf (← wrap (listLit (listOf intList) #[← eachIn states body]))
  let rows := distinct rows.flatten
  return (Array.range rows.size).filterMap fun i => if i % (rows.size / 3000 + 1) == 0 then rows[i]? else none

/-- What `Smaller` says for a pass, if all of `ranks` allow it. If not, the number of one that does not. -/
def smaller? (ranks : Array Rank) (S s t : Expr) (rankFns : Array Expr) (now after nowNames afterNames : Array Expr) (wrong : IO.Ref Nat) : PlaceM (Option Expr) := do
  let side (r : Rank) (raw names : Array Expr) : PlaceM (Option Expr) := do
    let some i := r.flag | return some (rankOf (r.x.expr names) (r.y.expr names))
    let some (v, h) ← flag? raw[i]! | return none
    let x := if v then r.x else r.x'
    if raw[i]!.isConst then return some (rankOf (x.expr names) (r.y.expr names))
    let (a, b) := (r.x.expr raw, r.x'.expr raw)
    let e := mkApp4 (mkConst ``cond [1]) (mkConst ``Int) raw[i]! a b
    let id ← mkFreshFVarId
    modify fun s => { s with lctx := s.lctx.mkLocalDecl id `n (mkConst ``Int) }
    define (.term (.fvar id) e)
    let same ← here (mkAppOptM (if v then ``cond_of_true else ``cond_of_false) #[raw[i]!, a, b, h])
    discard <| addFact (intEq (.fvar id) (x.expr names)) same
    return some (rankOf (.fvar id) (r.y.expr names))
  let mut proofs := #[]
  for i in [0:ranks.size] do
    let r := ranks[i]!
    let (some a, some b) := (← side r now nowNames, ← side r after afterNames) | wrong.set i; return none
    let st ← get
    if let some h ← here (follows? st (natLT b a)) then
      let mut out := mkAppN (mkConst ``smaller_now) #[S, rankFns[i]!, restOf (i + 1), t, s, h]
      for (h, j) in proofs.zipIdx.reverse do
        out := mkAppN (mkConst ``smaller_later) #[S, rankFns[j]!, restOf (j + 1), t, s, h, out]
      return some out
    let some h ← here (follows? st (mkNatLE b a)) | wrong.set i; return none
    proofs := proofs.push h
  wrong.set (ranks.size - 1)
  return none
where
  restOf (i : Nat) : Expr := listLit (.forallE `s S (mkConst ``Nat) .default) rankFns[i:].toArray

set_option maxRecDepth 1000 in
/-- Prepare the proof that the loops in `out` end side by side with what `q` wants. The
rest of the proof gets what puts it together once all jobs are done. -/
partial def withLoop (w : Walk) (R doneF Q : Expr) (q : Wanted) (needs : IO.Ref (Array Needs)) (xs : Array Expr) (entry : Leaf) (sets : Array Facts)
    (k : MetaM Expr → MetaM Expr) : MetaM Expr := do
  let ses := w.ses
  let parts ← entry.out.mapM partOf
  let types := parts.flatMap (·.fn.given)
  let init := parts.flatMap (·.init)
  let S ← product types
  let callsBefore := (← ses.calls.get).size
  let entrySets := sets ++ (← setsOf ses entry.items)
  withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"s{i}", t)) fun ss => do
  let split (vs : Array Expr) : Array (Array Expr) := Id.run do
    let mut out := #[]
    let mut at_ := 0
    for p in parts do
      out := out.push vs[at_:at_ + p.init.size].toArray
      at_ := at_ + p.init.size
    return out
  let stepAt (inputs : Part → Array Expr) (vs : Array Expr) : MetaM Expr := do
    sideBySide ((parts.zip (split vs)).map fun (p, vs) => mkAppN (mkConst (p.run.constName!.getPrefix ++ `step)) (inputs p ++ vs))
  -- Examples for the state before each pass.
  let next ← withLocalDeclD `s S fun s => do
    let vs ← fields ss.size s
    let nexts ← (parts.zip (split vs)).mapM fun (p, vs) =>
      p.fn.read "next" (mkAppN (mkConst (p.run.constName!.getPrefix ++ `step)) (p.inputs ++ vs) |>.replaceFVar ses.f (toExpr exampleFuel))
    let rec join (i : Nat) (got : Array Expr) (left : List (Part × Expr)) : MetaM Expr := do
      let (p, e) :: left := left | return listLit S #[← tuple got]
      eachIn e (← withLocalDeclD `a (← product p.fn.given) fun a => do mkLambdaFVars #[a] (← join (i + 1) (got ++ (← fields p.fn.given.size a)) left))
    mkLambdaFVars #[s] (← join 0 #[] (parts.zip nexts).toList)
  let states ← mkAppM ``trace #[next, toExpr (40 : Nat), ← tuple init]
  let onStates (body : Expr) : MetaM Expr := withLocalDeclD `s S fun s => do
    mkLambdaFVars #[s] (body.replaceFVars ss (← fields ss.size s))
  let rowsOf (values : Expr) : MetaM (Array (Array (Array Int))) := do
    let row ← mkAppM ``List.map #[← onStates values, states]
    let rows ← RuleInside.rowsOf (← w.wrap entry.items (listLit (listOf intList) #[row]))
    return rows.filter (!·.isEmpty)
  -- Variables that are known from the others.
  let mut same : Array (Nat × Expr) := #[]
  let mut start := 0
  for p in parts do
    let keeps ← unchanged p.run.constName!.getPrefix p.fn
    for i in [0:keeps.size] do if keeps[i]! then same := same.push (start + i, p.init[i]!)
    start := start + keeps.size
  if parts.size == 2 then
    let first := parts[0]!.init.size
    let mut pairs := #[]
    let mut tests := #[]
    for j in [first:ss.size] do
      if same.any (·.1 == j) then continue
      for i in [0:first] do
        if same.any (·.1 == i) then continue
        if ← isDefEq (← inferType ss[i]!) (← inferType ss[j]!) then
          if let some d ← synthInstance? (← mkAppM ``Decidable #[← mkEq ss[i]! ss[j]!]) then
            tests := tests.push (← mkAppOptM ``decide #[← mkEq ss[i]! ss[j]!, d])
            pairs := pairs.push (i, j)
    unless pairs.isEmpty do
      let rows := (← rowsOf (← numbersOf #[] tests)).flatten
      for h : i in [0:pairs.size] do
        let (a, b) := pairs[i]
        if !rows.isEmpty && rows.all (·[i]! == 1) && !same.any (·.1 == b) then same := same.push (b, ss[a]!)
  let same' := same
  let changing := (Array.range ss.size).filter fun i => !same'.any (·.1 == i)
  let merge (e : Expr) : Expr := e.replaceFVars (same'.map (ss[·.1]!)) (same'.map (·.2))
  let V ← product (parts.map fun p => mkConst p.fn.step)
  let code := merge (← stepAt (·.inputs) ss)
  let wrapPass (items : Array Item) (body : Expr) : MetaM Expr := do
    let body ← wrapItems ses items[entry.items.size:].toArray body
    w.wrap entry.items (← eachIn states (← onStates body))
  walk { w with wrap := wrapPass } parts.size code entry.items #[] fun node leaves => do
  -- What may be true before every pass.
  let mut cols ← colsOf (changing.map (ss[·]!)) false
  let own := cols.size
  cols := cols ++ (← colsOf xs true)
  let calls ← ses.calls.get
  for item in entry.items do
    if let .call id := item then
      let c ← nth calls id
      cols := cols ++ (← colsOf (← fields c.fn.returned.size c.r) true)
  for (_, e) in same do
    if (number? e).isNone && !cols.any (·.e == e) then cols := cols ++ (← colsOf #[e] true).filter fun c => !cols.any (·.e == c.e) && !c.flag
  let conds (l : Leaf) : Array Expr := l.items[entry.items.size:].toArray.filterMap fun | .cond c .. => some c | _ => none
  let code := leaves.flatMap fun l => conds l ++ l.out
  let sums := sumsIn code cols
  let moving (e : Expr) := changing.any fun i => e.containsFVar ss[i]!.fvarId!
  cols := cols ++ (sums.filter moving).map fun e => { e, sum := true }
  if ← growing.get then
    let nexts := leaves.filterMap fun l => if l.out.all fun e => lastName (e.getAppFn.constName?.getD .anonymous) == "next" then some (l.out.flatMap (·.getAppArgs)) else none
    let steps (k : Int) : Array Expr := (changing.filter fun i => !nexts.isEmpty && nexts.all fun vs => stepOf ss[i]! vs[i]! == some k).map (ss[·]!)
    if let (some x, some y) := ((steps 1)[0]?, (steps (-1))[0]?) then cols := cols.push { e := mkIntAdd x y, sum := true }
  let nums := (comparedIn (leaves.flatMap conds) cols).filter (·.1 < own)
  let flags := (Array.range own).filter fun i => cols[i]!.flag
  let mut guards : Array Guard := #[{}]
  for i in flags do guards := guards ++ #[{ flag := some (i, true) }, { flag := some (i, false) }]
  let plainGuards := guards
  for (i, c) in nums do
    for g in plainGuards do guards := guards ++ #[{ g with num := some (i, c, true) }, { g with num := some (i, c, false) }]
  let traces ← rowsOf (← numbersOf cols)
  if traces.isEmpty then throwError "no example gets to the loop"
  let rows := distinct traces.flatten
  -- Of two numbers that no pass changes and that are always the same, one is enough.
  let mut twice : Array Nat := #[]
  for i in [0:cols.size] do
    if cols[i]!.fixed && (Array.range i).any fun j => cols[j]!.fixed && !twice.contains j && rows.all fun r => r[i]! == r[j]! then twice := twice.push i
  let rows := spread (fun r => guards.map (·.on r)) 800 rows
  let consts := (constantsIn code).filter fun k => k.natAbs < 4294967296
  let cols' := cols
  let twice' := twice
  let moves (x : Option Nat) := x.any fun i => i < cols'.size && !cols'[i]!.fixed
  let limits := widest.push w.limit
  -- What is known about the numbers that no pass changes, and that a length is not negative.
  let mut sure : Array (Option Nat × Option Nat × Int) := #[]
  for i in [0:cols.size] do if cols[i]!.e.isAppOf ``Nat.cast then sure := sure.push (none, some i, 0)
  for s in sets do
    let (cands, dead) := (← s.cands.get, ← s.dead.get)
    for h : j in [0:cands.size] do
      if dead.contains j || cands[j].guard != {} then continue
      let .le a b k := cands[j].kind | continue
      let there (x : Option Nat) : Option (Option Nat) := match x with
        | none => some none
        | some x => (cols.findIdx? (·.e == s.vals[x]!)).map some
      if let (some a, some b) := (there a, there b) then sure := sure.push (a, b, k)
  let cands := guess cols guards limits consts rows fun a b => (moves a || moves b) && !a.any twice'.contains && !b.any twice'.contains
  let isNext (l : Leaf) := l.out.all fun e => lastName (e.getAppFn.constName?.getD .anonymous) == "next"
  let isDone (l : Leaf) := l.out.all fun e => lastName (e.getAppFn.constName?.getD .anonymous) == "done"
  let after (l : Leaf) : Array Expr := l.out.flatMap (·.getAppArgs)
  let assigned := leaves.flatMap fun l => if isNext l then ss.zip (after l) else #[]
  let near' := relatedIn (leaves.flatMap conds) (assigned ++ ss.zip init) cols
  -- The code does not bring the numbers of two loops together, but the examples can.
  let firstVars := ss[:parts[0]!.init.size].toArray
  let ofFirst := cols.map fun c => firstVars.any fun x => c.e.containsFVar x.fvarId!
  let ofSecond := cols.map fun c => ss[firstVars.size:].toArray.any fun x => c.e.containsFVar x.fvarId!
  let near' := near'.mapIdx fun i row => row.mapIdx fun j b => b || (ofFirst[i]! && ofSecond[j]!) || (ofSecond[i]! && ofFirst[j]!)
  let cands := if cands.size ≤ 120 then cands else cands.filter fun c => match c.kind with | .le (some a) (some b) _ => (near'[a]!)[b]! | _ => true
  let (cands, more) ← do
    let rows ← passRows S next states ss (fun vs => vs.mapIdx fun i v => match same'.find? (·.1 == i) with | some (_, e) => e.replaceFVars ss vs | none => v)
      cols (consts.toList) (max 1 (min 20 (20000 / (traces.foldl (· + ·.size) 1)))) fun e => w.wrap entry.items e
    let cands := staying cands guards limits rows cols.size
    pure (cands, (rows.filter fun r => cands.all (·.holds r 0)).map fun r => (r[:cols.size].toArray, r[cols.size:].toArray))
  let vals := cols.map (·.e)
  let abs (e : Expr) (vs : Array Expr) : Expr := (merge' same' ss e).replaceFVars ss vs
  let valsAt (vs : Array Expr) : MetaM (Array Expr) := do
    let get := vals.map fun e => abs e vs
    get.mapM openParts
  let first ← newPlace entry.items entrySets
  let demanded ← IO.mkRef (#[] : Array Nat)
  let started ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Nat (IO.Ref (Option Expr)))
  let kept ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap (Nat × Nat) (IO.Ref (Option Expr)))
  let places ← IO.mkRef (#[] : Array (IO.Ref Place))
  let nextVals ← leaves.mapM fun l => if isNext l then valsAt (after l) else return #[]
  let initVals ← valsAt init
  let usedBy (c : Cand) : Array Nat := Wanted.jobs.usedBy c
  let rec demand (facts : Facts) (j : Nat) : MetaM Unit := do
    demanded.modify (·.push j)
    let c := (← facts.cands.get)[j]!
    let hyp := (← facts.hyps.get)[j]!
    let needed : MetaM Bool := return !(← ses.dead.get).contains hyp.fvarId!
    let kill := ses.kill facts j limits (demand facts)
    let at_ (values : Array Expr) : PlaceM (Option Expr) := do
      let mut names := values
      for i in usedBy c do names := names.set! i (← named values[i]!)
      cand? c names #[]
    let p ← addJob ses s!"at the start: {repr c}" first (c.says initVals #[]) (at_ initVals) kill needed
    started.modify (·.insert j p)
    for h : i in [0:leaves.size] do
      if isNext leaves[i] then
        let p ← addJob ses s!"after a pass: {repr c}" (← nth (← places.get) i) (c.says nextVals[i]! #[]) (at_ nextVals[i]!) kill needed
        kept.modify (·.insert (i, j) p)
  let sure' := sure
  let guards' := guards
  freshFacts (sure := sure') (guards := guards') (near := near') ses cands vals #[] demand fun facts => do
  for id in [callsBefore:(← ses.calls.get).size] do ses.around.modify (·.insert id facts)
  for l in leaves do
    places.modify (·.push (← newPlace l.items (sets ++ #[facts] ++ (← setsOf ses l.items))))
  let places ← places.get
  -- The numbers that get smaller.
  let passes := distinctPairs (traces.flatMap fun t => (t.zip t[1:].toArray))
  let rankConsts := #[0] ++ consts.filter (0 < ·)
  let banned ← IO.mkRef (#[] : Array Rank)
  let choose : MetaM (Array Rank) := do
    let few (ps : Array (Array Int × Array Int)) := (Array.range ps.size).filterMap fun i => if i % (ps.size / 500 + 1) == 0 then ps[i]? else none
    let try_ := chooseRanks (togetherIn (leaves.flatMap conds) cols) cols rankConsts (← banned.get)
    let some r := try_ (few passes ++ few more) <|> try_ (few passes) | throwError "nothing gets smaller"
    return r
  let ranks ← IO.mkRef (← choose)
  let version ← IO.mkRef 0
  let rankFns : MetaM (Array Expr) := do
    let vals := vals.map (merge' same' ss)
    (← ranks.get).mapM fun r => onStates (r.expr vals)
  let proofs ← leaves.mapIdxM fun i l => do
    let place ← nth places i
    if isNext l then
      let vs := after l
      let wrong ← IO.mkRef 0
      let of ← IO.mkRef 0
      let s ← tuple (ss.map merge)
      let t ← tuple vs
      let p ← addJob ses "what gets smaller" place (do mkAppM ``Smaller #[listLit (.forallE `s S (mkConst ``Nat) .default) (← rankFns), t, s]) (do
        of.set (← version.get)
        let mut names := nextVals[i]!
        for r in ← ranks.get do
          for x in #[r.x, r.x', r.y] do
            if let .col c := x then names := names.set! c (← named nextVals[i]![c]!)
        smaller? (← ranks.get) S s t (← rankFns) vals nextVals[i]! vals names wrong) (do
          let now ← ranks.get
          if (← of.get) == (← version.get) then
            banned.modify (·.push now[← wrong.get]!)
            if (← banned.get).size > 12 then throwError "nothing gets smaller"
            ranks.set (← choose)
            version.modify (· + 1))
      -- Other proofs may be about numbers that turned out to be wrong.
      let jobs ← ses.jobs.get
      if let some job := jobs.back? then
        ses.jobs.set <| jobs.pop.push { job with needed := do
          if (← of.get) != (← version.get) then p.set none
          return true }
      let equal : Array (IO.Ref (Option Expr)) ← same.mapM fun (j, e) => do
        let to := (abs' same' ss vs e)
        let goal ← mkEq vs[j]! to
        addJob ses "what stays equal" place (return goal) (do
          if vs[j]! == to then return some (← here (mkEqRefl to))
          unless isNum (← here (inferType to)) do return none
          let (g, h) ← clean goal
          let st ← get
          let some p ← here (follows? st g) | return none
          return some (← here (mkEqMPR h p))) (throwError "two loops do not go on in the same way")
      return do
        let some smaller ← p.get | throwError "no proof"
        let equal ← equal.mapM fun p => do
          let some p ← p.get | throwError "no proof"
          return p
        return (smaller, equal, (none : Option (Array Expr)))
    else if isDone l then
      let vs := after l
      let end_ ← q.jobs ses place vs
      return do return (← end_, #[], some vs)
    else
      let p ← impossibleJob ses place
      return do
        let some p ← p.get | throwError "no proof"
        return (p, #[], none)
  let startsEqual ← (same.filter fun (j, e) => e != init[j]!).mapM fun (j, e) => do
    let to := abs' same' ss init e
    addJob ses "what is equal at the start" first (mkEq init[j]! to) (do
      if init[j]! == to then return some (← here (mkEqRefl to))
      unless isNum (← here (inferType to)) do return none
      let st ← get
      here (follows? st (← here (mkEq init[j]! to)))) (throwError "two loops do not start in the same way")
  k do
    -- Everything is proved: put it together.
    let dead ← ses.dead.get
    let hyps ← facts.hyps.get
    let cands ← facts.cands.get
    let used := (← demanded.get).filter fun j => !dead.contains hyps[j]!.fvarId!
    let props (vs : Array Expr) : MetaM (Array Expr) := do
      let equal ← same.mapM fun (j, e) => do mkEq vs[j]! (abs' same' ss vs e)
      let values ← valsAt vs
      return equal ++ (← used.mapM fun j => cands[j]!.says values #[])
    let I ← onTuple S ss.size (← mkLambdaFVars ss (conj (← props ss)))
    let get (p : Option (IO.Ref (Option Expr))) : MetaM Expr := do
      let some p := p | throwError "no proof"
      let some p ← p.get | throwError "no proof"
      return p
    let ranksFn ← rankFns
    let rankList := listLit (.forallE `s S (mkConst ``Nat) .default) ranksFn
    let nextOf (vs : Array Expr) : MetaM Expr := sideBySide ((parts.zip (split vs)).map fun (p, vs) => p.fn.next vs)
    let nextF ← withLocalDeclD `s S fun s => do mkLambdaFVars #[s] (← nextOf (← fields ss.size s))
    let after_ (s : Expr) : Expr := mkAppN (mkConst ``After) #[V, S, R, nextF, doneF, I, Q, rankList, s]
    let needs ← needs.get
    let s' ← tuple (ss.map merge)
    let body ← assemble ses needs V (after_ s') (fun i => do
      let (p, equal, vs?) ← (← nth proofs i)
      let l := leaves[i]!
      let v ← sideBySide l.out
      let now (h : Expr) : MetaM Expr := return mkAppN (mkConst ``Goal.now) #[V, after_ s', v, h]
      if let some vs := vs? then
        return ← now (mkAppN (mkConst ``After.done) #[V, S, R, nextF, doneF, I, Q, rankList, s', v, ← tuple vs, ← mkEqRefl v, p])
      unless isNext l do
        return ← mkFalseElim (mkApp3 (mkConst ``Goal) V (after_ s') (← lamF ses v)) p
      let vs := after l
      let keeps ← used.mapM fun j => do get ((← kept.get)[(i, j)]?)
      let all := allOf (← props vs) (equal ++ keeps)
      now (mkAppN (mkConst ``After.next) #[V, S, R, nextF, doneF, I, Q, rankList, s', v, ← tuple vs, ← mkEqRefl v, all, p])) node
    -- From the variables that are known from others to all of them.
    let ps ← props ss
    let pass ← withLocalDeclD `h (conj ps) fun h => do
      let hs := partsOf ps h
      let mut proof := body.replaceFVars (used.map (hyps[·]!)) hs[same.size:].toArray
      let mut rest := ss.map merge
      for i in (List.range same.size).reverse do
        let (j, _) := same[i]!
        let now := rest
        let motive ← withLocalDeclD `z types[j]! fun z => do
          let vs := now.set! j z
          let code ← stepAt (·.inputs) vs
          mkLambdaFVars #[z] (mkApp3 (mkConst ``Goal) V (after_ (← tuple vs)) (← lamF ses code))
        -- `motive ss[j]` from `motive (merge ss[j])`
        proof ← mkEqMPR (← mkCongrArg motive hs[i]!) proof
        rest := rest.set! j ss[j]!
      mkLambdaFVars (ss.push h) proof
    let pass ← withLocalDeclD `s S fun s => do
      withLocalDeclD `h (I.beta #[s]) fun h => do
        mkLambdaFVars #[s, h] (pass.beta ((← fields ss.size s).push h))
    let nat := mkConst ``Nat
    let step ← withLocalDeclsDND #[(`b, nat), (`s, S)] fun ys => do
      mkLambdaFVars ys (← stepAt (fun p => p.inputs.map (·.replaceFVar ses.f ys[0]!)) (← fields ss.size ys[1]!))
    let runAt (b k : Expr) (vs : Array Expr) : MetaM Expr := do
      sideBySide ((parts.zip (split vs)).map fun (p, vs) => mkAppN p.run (p.inputs.map (·.replaceFVar ses.f b) ++ #[k] ++ vs))
    let run ← withLocalDeclsDND #[(`b, nat), (`k, nat), (`s, S)] fun ys => do
      mkLambdaFVars ys (← runAt ys[0]! ys[1]! (← fields ss.size ys[2]!))
    -- What `run` does with the outcome of a pass.
    let goesOn (b k : Expr) : MetaM (Array Expr) := parts.mapM fun p => do
      let info ← getConstInfoInduct p.fn.step
      let alts ← info.ctors.toArray.mapM fun (c : Name) => do
        forallTelescope (← inferType (mkConst c)) fun ys _ => do
          mkLambdaFVars ys (if lastName c == "next" then mkAppN p.run (p.inputs.map (·.replaceFVar ses.f b) ++ #[k] ++ ys) else mkAppN (mkConst c) ys)
      return .lam `v (mkConst p.fn.step) (mkAppN (mkConst (p.fn.step ++ `casesOn) [1]) (#[.lam `x (mkConst p.fn.step) (mkConst p.fn.step) .default, .bvar 0] ++ alts)) .default
    let runs ← withLocalDeclsDND #[(`b, nat), (`k, nat), (`s, S)] fun ys => do
      let after ← goesOn ys[0]! ys[1]!
      let vs := split (← fields ss.size ys[2]!)
      ((parts.zip vs).zip after).mapM fun ((p, vs), after) => do
        let inputs := p.inputs.map (·.replaceFVar ses.f ys[0]!)
        let ns := p.run.constName!.getPrefix
        let type ← mkForallFVars ys (← mkEq (mkAppN p.run (inputs ++ #[mkNatSucc ys[1]!] ++ vs)) (after.beta #[mkAppN (mkConst (ns ++ `step)) (inputs ++ vs)]))
        proved type (← `(tactic| (
          intro b k s
          simp only [$(mkIdent (ns ++ `run)):ident]
          generalize $(mkIdent (ns ++ `step)) .. = z
          cases z <;> rfl)))
    let goes (T of : Expr) (to : Expr → Expr → Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclsDND #[(`b, nat), (`k, nat), (`s, S), (`t, T)] fun ys => do
        let #[b, k, s, t] := ys | throwError "no variables"
        withLocalDeclD `h (← mkEq (step.beta #[b, s]) (of.beta #[t])) fun h => do
          let after ← goesOn b k
          let first := runs.map (·.beta #[b, k, s])
          let first ← if first.size == 1 then pure first[0]! else mkAppM ``pair_eq #[first[0]!, first[1]!]
          let motive ← withLocalDeclD `v V fun v => do
            let vs ← if parts.size == 1 then pure #[v] else pure #[← mkAppM ``Prod.fst #[v], ← mkAppM ``Prod.snd #[v]]
            mkLambdaFVars #[v] (← sideBySide ((after.zip vs).map fun (a, v) => a.beta #[v]))
          let then_ ← mkCongrArg motive h
          let to ← to b k t
          let from_ := run.beta #[b, mkNatSucc k, s]
          let mid := motive.beta #[step.beta #[b, s]]
          mkLambdaFVars (ys.push h) (mkAppN (mkConst ``Eq.trans [1]) #[V, from_, mid, to, first, then_])
    let onNext ← goes S nextF fun b k t => do runAt b k (← fields ss.size t)
    let onDone ← goes R doneF fun _ _ t => return doneF.beta #[t]
    let starts ← used.mapM fun j => do get ((← started.get)[j]?)
    let equal ← same.mapM fun (j, e) => do
      if e == init[j]! then mkEqRefl e else
        let some i := (same.filter fun (j, e) => e != init[j]!).findIdx? (·.1 == j) | throwError "no proof"
        get startsEqual[i]?
    let start := allOf (← props init) (equal ++ starts)
    return mkAppN (mkConst ``loop) #[V, S, R, step, run, nextF, doneF, I, Q, rankList, onNext, onDone, pass, ← tuple init, start]
where
  /-- The constant that a pass adds to `x`. -/
  stepOf (x now : Expr) : Option Int := do
    let (``BitVec.toInt, #[_, b]) := now.getAppFnArgs | none
    let (``BitVec.ofInt, #[_, e]) := b.getAppFnArgs | none
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => if b == x then number? a else if a == x then number? b else none
    | (``HSub.hSub, #[_, _, _, _, a, b]) => if a == x then (number? b).map (- ·) else none
    | _ => none
  distinctPairs (ps : Array (Array Int × Array Int)) : Array (Array Int × Array Int) := Id.run do
    let mut seen : Std.HashSet (Array Int × Array Int) := {}
    let mut out := #[]
    for p in ps do
      unless seen.contains p do
        seen := seen.insert p
        out := out.push p
    return out
  merge' (same : Array (Nat × Expr)) (ss : Array Expr) (e : Expr) : Expr := e.replaceFVars (same.map (ss[·.1]!)) (same.map (·.2))
  abs' (_ : Array (Nat × Expr)) (ss vs : Array Expr) (e : Expr) : Expr := e.replaceFVars ss vs

/-! ### Functions and rules -/

/-- Make sure that each call has a theorem for what the proofs use. Returns whether there is more to prove. -/
partial def provideAll (ses : Session) (needs : IO.Ref (Array Needs)) (limit : Int)
    (solve : Contract → Array Cand → Array Nat → MetaM (Array Nat)) : MetaM Bool := do
  let mut again := false
  let mut used : Std.HashSet FVarId := {}
  for job in ← ses.jobs.get do
    unless ← job.needed do continue
    if let some p ← job.proof.get then used := (collectFVars {} p).fvarIds.foldl (·.insert ·) used
  for n in ← needs.get do
    if let some p ← n.proof.get then used := (collectFVars {} p).fvarIds.foldl (·.insert ·) used
  for c in ← ses.calls.get do
    let theirs := match c.other with | some (_, ct, facts) => #[(true, ct, facts)] | none => #[]
    for (other, ct, facts) in #[(false, c.own, c.ownSays)] ++ theirs do
      let (cands, hyps) := (← facts.cands.get, ← facts.hyps.get)
      let want := (Array.range cands.size).filter fun j => used.contains hyps[j]!.fvarId! || (other && cands[j]!.kind matches .same ..)
      if other && want.isEmpty then continue
      if let some (_, wants, _) ← ct.proved.get then if want.all wants.contains then continue
      let bad ← solve ct cands want
      again := true
      unless bad.isEmpty do
        for j in bad do ses.kill facts j ct.limits fun _ => return ()
        continue
      let some (pres, _, _) ← ct.proved.get | throwError "no theorem"
      for p in pres do
        if (← needs.get).any fun n => n.call == c.id && n.other == other && n.pre == p then continue
        let vals := ct.preCols.map (·.e.beta ct.args)
        let cand := (← ct.pre.get)[p]!
        let place ← newPlace c.items ((← ses.base.get) ++ ((← ses.around.get)[c.id]?).toArray ++ (← setsOf ses c.items)) (← ses.given.get)
        let proof ← addJob ses s!"what a call needs: {repr cand}" place (cand.says vals ct.args) (do
          let mut names := vals
          for i in Wanted.jobs.usedBy cand do names := names.set! i (← named vals[i]!)
          cand? cand names ct.args) (do
            unless (← ct.preDead.get).contains p do
              ct.preDead.modify (·.insert p)
              ct.proved.set none
              if let some weak := cand.weaker? (widest.push limit) then
                unless (← ct.pre.get).contains weak do ct.pre.modify (·.push weak)) (return !(← ct.preDead.get).contains p)
        needs.modify (·.push ⟨c.id, other, p, proof⟩)
  return again

/-- What calls of the same functions are known to return: what they need, what they say and the theorem. -/
initialize solved : IO.Ref (Array (Expr × Array Cand × Array Cand × Expr)) ← IO.mkRef #[]

/-- A theorem from another call of the same functions, if it says enough and needs nothing new. -/
def known? (ct : Contract) (cands : Array Cand) (want : Array Nat) : MetaM (Option (Array Nat × Array Nat × Expr)) := do
  let (pre, dead) := (← ct.pre.get, ← ct.preDead.get)
  for (calls, needs, says, thm) in (← solved.get).reverse do
    unless calls == ct.calls && want.all (fun j => says.contains cands[j]!) do continue
    let some says ← pure (says.mapM cands.idxOf?) | continue
    let some needs ← pure (needs.mapM pre.idxOf?) | continue
    if needs.any dead.contains then continue
    return some (needs, says, thm)
  return none

/-- Prove what a contract says: the calls end, and `want` holds. Gives what turned out to be wrong. -/
partial def solve (limit : Int) (ct : Contract) (cands : Array Cand) (want : Array Nat) : MetaM (Array Nat) := do
  if let some old ← known? ct cands want then
    ct.proved.set (some old)
    return #[]
  let bad ← IO.mkRef (#[] : Array Nat)
  withLocalDeclsDND (ct.types.mapIdx fun i t => (Name.mkSimple s!"x{i}", t)) fun xs => do
  withLocalDeclD `f (mkConst ``Nat) fun f => do
  let ses ← newSession f
  let pre ← ct.pre.get
  let vals := ct.preCols.map (·.e.beta xs)
  freshFacts ses pre vals xs (fun _ _ => return ()) fun given => do
  given.dead.set (← ct.preDead.get)
  given.reduce
  ses.base.set #[given]
  let n := ct.fns.size
  let e := ct.calls.beta (xs.push f)
  let code ← sideBySide (← (besides n e).mapM fun c => do
    let some c' ← delta? c | throwError "no definition"
    return c'.headBeta)
  let V ← product (ct.fns.map fun fn => mkConst fn.step)
  let returned := ct.fns.flatMap (·.returned)
  let R ← product returned
  let doneF ← withLocalDeclD `r R fun r => do
    let rs ← fields returned.size r
    let first := ct.fns[0]!.returned.size
    mkLambdaFVars #[r] (← sideBySide (ct.fns.mapIdx fun i fn => fn.done (if i == 0 then rs[:first].toArray else rs[first:].toArray)))
  let q : Wanted := ⟨want.map fun j => (j, cands[j]!), fun rs => return ct.cols.map (·.beta (xs ++ rs)), (xs ++ ·), bad⟩
  let Q ← withLocalDeclD `r R fun r => do mkLambdaFVars #[r] (conj (← q.props (← fields returned.size r)))
  let P := mkApp4 (mkConst ``Result) V R doneF Q
  let A ← product ct.types
  let wrap (items : Array Item) (body : Expr) : MetaM Expr := do
    let body ← wrapItems ses items body
    eachIn ct.samples (← withLocalDeclD `a A fun a => do mkLambdaFVars #[a] (body.replaceFVars xs (← fields xs.size a)))
  let w : Walk := ⟨ses, wrap, limit⟩
  let needs ← IO.mkRef #[]
  let isNamed (s : String) (e : Expr) := lastName (e.getAppFn.constName?.getD .anonymous) == s
  let finish (tree : Node) (proofs : Array (MetaM Expr)) : MetaM Expr := do
    ses.settle (provideAll ses needs limit fun ct cands want => solve limit ct cands want)
    let proof ← assemble ses (← needs.get) V P (fun i => proofs[i]!) tree
    let hyps ← given.hyps.get
    let used := (collectFVars {} proof).fvarIds
    let pres := (Array.range hyps.size).filter fun j => used.contains hyps[j]!.fvarId!
    let whole ← mkLambdaFVars (xs ++ pres.map (hyps[·]!)) (← mkAppM ``Goal.ends #[proof])
    let body ← withLocalDeclD `r R fun r => do
      mkLambdaFVars #[r] (mkAnd (mkApp3 (mkConst ``Ends) V (← lamF ses e) (doneF.beta #[r])) (Q.beta #[r]))
    let type ← mkForallFVars (xs ++ pres.map (hyps[·]!)) (mkApp2 (mkConst ``Exists [1]) R body)
    let thm ← mkAuxTheorem (← instantiateMVars type) (← instantiateMVars whole)
    let needs ← given.cands.get
    solved.modify (·.push (ct.calls, pres.map (needs[·]!), want.map (cands[·]!), thm))
    ct.proved.set (some (pres, want, thm))
    return thm
  try
    discard <| walk w n code #[] #[] fun tree leaves => do
      let rec go (i : Nat) (proofs : Array (MetaM Expr)) : MetaM Expr := do
        let some l := leaves[i]? | finish tree proofs
        if l.out.all (isNamed "run") then
          withLoop w R doneF Q q needs xs l #[given] fun p => go (i + 1) (proofs.push p)
        else
          let place ← newPlace l.items (#[given] ++ (← setsOf ses l.items))
          let v ← sideBySide l.out
          if l.out.all (isNamed "done") then
            let rs := l.out.flatMap (·.getAppArgs)
            let end_ ← q.jobs ses place rs
            go (i + 1) <| proofs.push do
              let r ← tuple rs
              let p ← withLocalDeclD `r R fun x => do
                mkLambdaFVars #[x] (mkAnd (← mkEq v (doneF.beta #[x])) (Q.beta #[x]))
              let both := mkApp4 (mkConst ``And.intro) (← mkEq v (doneF.beta #[r])) (Q.beta #[r]) (← mkEqRefl v) (← end_)
              return mkAppN (mkConst ``Goal.now) #[V, P, v, mkAppN (mkConst ``Exists.intro [1]) #[R, p, r, both]]
          else
            let p ← impossibleJob ses place
            go (i + 1) <| proofs.push do
              let some p ← p.get | throwError "no proof"
              mkFalseElim (mkApp3 (mkConst ``Goal) V P (← lamF ses v)) p
      go 0 #[]
    return #[]
  catch ex =>
    let bad ← bad.get
    if bad.isEmpty then throw ex else return bad

/-- Prove a rule with loops from what is true before every pass of them. -/
def insideRule (g : MVarId) : MetaM Unit := g.withContext do
  let target ← whnfR (← instantiateMVars (← g.getType))
  let (``Exists, #[_, .lam _ _ body _]) := target.getAppFnArgs | throwError "not a rule"
  let limit := ((← lengthLimit?).bind (·.int?)).getD 9223372036854775807
  let mut xs := #[]
  let mut given := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if ← isProp type then given := given.push (type, d.toExpr) else xs := xs.push d.toExpr
  withLocalDeclD `f (mkConst ``Nat) fun f => do
    let some (V, e, y) := (body.instantiate1 f).eq? | throwError "not a rule"
    let ses ← newSession f
    ses.given.set given
    let types ← xs.mapM fun x => do instantiateMVars (← inferType x)
    let A ← product types
    let numbers := toExpr (← constantsOf e).toList
    let samples ← mkAppM ``List.map #[← mkAppOptM ``Sample.make #[A, none, numbers], ← mkAppM ``List.range #[toExpr (3000 : Nat)]]
    let wrap (items : Array Item) (body : Expr) : MetaM Expr := do
      let body ← wrapItems ses items body
      eachIn samples (← withLocalDeclD `a A fun a => do mkLambdaFVars #[a] (body.replaceFVars xs (← fields xs.size a)))
    let w : Walk := ⟨ses, wrap, limit⟩
    let needs ← IO.mkRef #[]
    let P ← withLocalDeclD `v V fun v => do mkLambdaFVars #[v] (← mkEq v y)
    let proof ← walk w 1 e #[] #[] fun tree leaves => do
      let proofs ← leaves.mapM fun l => do
        let v := l.out[0]!
        let place ← newPlace l.items (← setsOf ses l.items) given
        if lastName (v.getAppFn.constName?.getD .anonymous) == "done" && v.getAppNumArgs == 1 then
          let b := v.appArg!
          let p ← addJob ses "the rule" place (return isTrue_ b true) (do
            if let some h ← holds? b then return some h
            let some no ← refuted? | return none
            return some (← here (mkFalseElim (isTrue_ b true) no))) (throwError "the rule may be false")
          return do
            let some p ← p.get | throwError "no proof"
            return mkAppN (mkConst ``Goal.now) #[V, P, v, ← mkCongrArg v.appFn! p]
        else
          let p ← impossibleJob ses place
          return do
            let some p ← p.get | throwError "no proof"
            mkFalseElim (mkApp3 (mkConst ``Goal) V P (← lamF ses v)) p
      ses.settle (provideAll ses needs limit fun ct cands want => solve limit ct cands want)
      assemble ses (← needs.get) V P (fun i => proofs[i]!) tree
    let whole ← instantiateMVars (← mkAppM ``start #[proof])
    g.assign whole

/-- `inside_rule grow` also looks at what `growing` says. -/
elab "inside_rule" grow:(&" grow")? : tactic => do
  let g ← getMainGoal
  growing.set grow.isSome
  wanted.set {}
  cleaner.set none
  cleaned.set {}
  rowsSeen.set {}
  solved.set #[]
  -- The theorems of calls have to be checked before the next attempt starts.
  withOptions (fun o => (o.setBool `vergo.any_results true).setBool `Elab.async false) <| insideRule g
  replaceMainGoal []

end RuleInside
