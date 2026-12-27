import RuleText
import RuleSplit

/- What net/url's `unescape` returns. url.QueryUnescape and url.PathUnescape
   call it, and url.Parse does for each part of a URL.

   Go first reads the whole text to check each `%` and to count them, and then
   writes the result. Here `badEscape` says whether it finds an error, and
   `unescaped` is the text that it returns, which is empty after an error. Both
   depend on the mode, which says what part of a URL the text is. This is proved
   here once, for a copy of the function as Vergo models it. -/
namespace RuleUnescape
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- For each byte the modes in which it can stand for itself, and 128 for a hex digit. -/
def table : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 12, 0, 95, 0, 95, 12, 76, 76, 76, 95, 93, 127,
  127, 65, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 79, 93, 12, 95, 12, 64, 67, 255, 255, 255, 255, 255, 255, 127, 127, 127, 127, 127, 127,
  127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 12, 0, 12, 0, 127, 0, 255, 255, 255, 255, 255, 255, 127, 127, 127, 127, 127,
  127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 0, 0, 0, 127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0]

def hex (c : BitVec 8) : Bool := decide (((BitVec.ofNat 8 ((table[c.toNat]?).getD 0)) &&& 128) ≠ 0)
/-- What a hex digit stands for. -/
def digit (c : BitVec 8) : BitVec 8 := (9 * (c >>> (6 : Nat))) + (c &&& 15)
/-- Whether Go writes a byte with a `%` in this mode. -/
def escapes (c mode : BitVec 8) : Bool := decide (((BitVec.ofNat 8 ((table[c.toNat]?).getD 0)) &&& mode) = 0)
/-- What two hex digits stand for. -/
def pair (a b : BitVec 8) : BitVec 8 := digit a <<< (4 : Nat) ||| digit b

/-- Whether `%` cannot have `a` and `b` after it. Mode 4 is a host and 8 a zone in it, where `%25` is fine. -/
def badPair (mode a b : BitVec 8) : Bool :=
  !(hex a && hex b) || (!decide (a = 50 ∧ b = 53) && (decide (mode = 4) && decide (digit a < 8) || decide (mode = 8) && !decide (pair a b = 32) && escapes (pair a b) 4))
/-- Whether another byte than `%` cannot be there. -/
def badByte (mode c : BitVec 8) : Bool := !decide (c = 43) && (decide (mode = 4) || decide (mode = 8)) && decide (c < 128) && escapes c mode

/-- Whether `unescape` returns an error. -/
def badEscape (s : Text) (mode : BitVec 8) : Bool :=
  match s with
  | [] => false
  | c :: s => if c = 37 then (match s with | a :: b :: s => badPair mode a b || badEscape s mode | _ => true) else badByte mode c || badEscape s mode

/-- What a text stands for if it has no error. Only in a query, mode 32, `+` is a space. -/
def decoded (s : Text) (mode : BitVec 8) : Text :=
  match s with
  | [] => []
  | c :: s => if c = 37 then (match s with | a :: b :: s => pair a b :: decoded s mode | _ => []) else
    (if c = 43 ∧ mode = 32 then 32 else c) :: decoded s mode

/-- The text that `unescape` returns. -/
def unescaped (s : Text) (mode : BitVec 8) : Text := if badEscape s mode then [] else decoded s mode
/-- The kind of the error that `unescape` returns, or 0. -/
def escapeError (s : Text) (mode : BitVec 8) : BitVec 8 := if badEscape s mode then 255 else 0

/-! ### Facts about the result -/

theorem bad_pair {mode a b : BitVec 8} {s : Text} : badEscape (37 :: a :: b :: s) mode = (badPair mode a b || badEscape s mode) := by
  conv => lhs; unfold badEscape
  exact if_pos rfl
theorem bad_byte {mode c : BitVec 8} {s : Text} (h : c ≠ 37) : badEscape (c :: s) mode = (badByte mode c || badEscape s mode) := by
  conv => lhs; unfold badEscape
  exact if_neg h
theorem decoded_pair {mode a b : BitVec 8} {s : Text} : decoded (37 :: a :: b :: s) mode = pair a b :: decoded s mode := by
  conv => lhs; unfold decoded
  exact if_pos rfl
theorem decoded_byte {mode c : BitVec 8} {s : Text} (h : c ≠ 37) : decoded (c :: s) mode = (if c = 43 ∧ mode = 32 then 32 else c) :: decoded s mode := by
  conv => lhs; unfold decoded
  exact if_neg h

theorem decoded_size (n : Nat) (s : Text) (mode : BitVec 8) (h : s.length ≤ n) : (decoded s mode).length ≤ s.length := by
  induction n generalizing s with
  | zero => rw [List.length_eq_zero_iff.mp (by omega : s.length = 0)]; exact Nat.le_refl _
  | succ n ih =>
    unfold decoded
    split
    · exact Nat.le_refl _
    · next c s =>
      split
      · split
        · next a b s => have := ih s (by simp only [List.length_cons] at h; omega); simp only [List.length_cons]; omega
        · exact Nat.zero_le _
      · have := ih s (by simp only [List.length_cons] at h; omega); simp only [List.length_cons]; omega
theorem unescaped_size (s : Text) (mode : BitVec 8) : (unescaped s mode).length ≤ s.length := by
  unfold unescaped
  split
  · exact Nat.zero_le _
  · exact decoded_size _ s mode (Nat.le_refl _)

/-- After an error the text is empty. -/
theorem unescaped_bad {s : Text} {mode : BitVec 8} (h : badEscape s mode = true) : unescaped s mode = [] := if_pos h

theorem decoded_plain {s : Text} {mode : BitVec 8} (h : 37 ∉ s) (plus : mode = 32 → 43 ∉ s) : decoded s mode = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.mem_cons, not_or] at h plus
    rw [decoded_byte (Ne.symm h.1), ih h.2 fun e => (plus e).2, if_neg fun e => (plus e.2).1 e.1.symm]
/-- Without an error a text without `%` stands for itself, if it has no `+` in a query. -/
theorem unescaped_plain {s : Text} {mode : BitVec 8} (fine : badEscape s mode = false) (h : 37 ∉ s) (plus : mode = 32 → 43 ∉ s) : unescaped s mode = s := by
  rw [unescaped, fine]; exact decoded_plain h plus
/-- Outside of a host there is no error without a `%`. -/
theorem fine_plain {s : Text} {mode : BitVec 8} (host : mode ≠ 4) (zone : mode ≠ 8) (h : 37 ∉ s) : badEscape s mode = false := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [List.mem_cons, not_or] at h
    rw [bad_byte (Ne.symm h.1), ih h.2]
    simp only [badByte, decide_eq_false host, decide_eq_false zone, Bool.or_false, Bool.and_false, Bool.false_and]

/-! ### The function, as Vergo models it -/

section
def up (k x : Int) : Int := (BitVec.ofInt 64 (k + x)).toInt
def byte (s : Text) (i : Int) : BitVec 8 := (s[i.toNat]?).getD 0
def Has (s : Text) (i : Int) : Prop := 0 ≤ i ∧ i < (s.length : Int)
def Cuts (s : Text) (i j : Int) : Prop := 0 ≤ i ∧ i ≤ j ∧ j ≤ (s.length : Int)
def part (s : Text) (i j : Int) : Text := (s.take (Int.toNat j)).drop (Int.toNat i)
def both (a b : BitVec 8) : BitVec 8 := (if (4 : Nat) < 8 then digit a <<< (4 : Nat) else 0) ||| digit b
instance (s : Text) (i : Int) : Decidable (Has s i) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : Text) (i j : Int) : Decidable (Cuts s i j) := inferInstanceAs (Decidable (_ ∧ _))

variable {S E : Type} (next : Bool → Int → Bool → Int → Text → BitVec 8 → S) (done : Text → E → S) (panic : S) (good bad : E)

/-- One pass of the first loop, at a `%`. -/
def goPair (s : Text) (mode : BitVec 8) (n : Int) (p : Bool) (i : Int) : S :=
  let short := if Cuts s i s.length then (if ((part s i s.length).length : Int) > 3 then (if 0 ≤ 0 ∧ 0 ≤ 3 ∧ 3 ≤ ((part s i s.length).length : Int) then done [] bad else panic)
    else done [] bad) else panic
  let wrong := if Cuts s i (up 3 i) then done [] bad else panic
  let fine := next false (up 1 n) p (up 3 i) [] 0
  let zone := if mode = 8 then (if Has s (up 1 i) then (if Has s (up 2 i) then (if Cuts s i (up 3 i) then (if part s i (up 3 i) ≠ [37, 50, 53] then
    (if both (byte s (up 1 i)) (byte s (up 2 i)) ≠ 32 then (if escapes (both (byte s (up 1 i)) (byte s (up 2 i))) 4 then wrong else fine) else fine) else fine) else panic) else panic) else panic) else fine
  if up 2 i ≥ (s.length : Int) then short else if Has s (up 1 i) then (if hex (byte s (up 1 i)) then (if Has s (up 2 i) then (if hex (byte s (up 2 i)) then
    (if mode = 4 then (if Has s (up 1 i) then (if digit (byte s (up 1 i)) < 8 then (if Cuts s i (up 3 i) then (if part s i (up 3 i) ≠ [37, 50, 53] then wrong else zone) else panic) else zone) else panic)
      else zone) else short) else panic) else short) else panic

/-- One pass of the first loop, at another byte. -/
def goByte (s : Text) (mode : BitVec 8) (n : Int) (p : Bool) (i : Int) : S :=
  let fine := next false n p (up 1 i) [] 0
  let stray := if Has s i then (if byte s i < 128 then (if Has s i then (if escapes (byte s i) mode then (if Cuts s i (up 1 i) then done [] bad else panic) else fine) else panic) else fine) else panic
  if byte s i = 43 then next false n (decide (mode = 32)) (up 1 i) [] 0 else if mode = 4 then stray else if mode = 8 then stray else fine

/-- Between the loops. -/
def goBetween (s : Text) (mode : BitVec 8) (n : Int) (p : Bool) : S :=
  let writes := if mode = 32 then (if (BitVec.ofInt 64 ((s.length : Int) - (BitVec.ofInt 64 (2 * n)).toInt)).toInt < 0 then panic else next true 0 false 0 [] 32)
    else (if (BitVec.ofInt 64 ((s.length : Int) - (BitVec.ofInt 64 (2 * n)).toInt)).toInt < 0 then panic else next true 0 false 0 [] 43)
  if n = 0 then (if p then writes else done s good) else writes

/-- One pass of the second loop. -/
def goWrite (s : Text) (i : Int) (t : Text) (plus : BitVec 8) : S :=
  if i < (s.length : Int) then (if Has s i then (if byte s i = 37 then (if Has s (up 1 i) then (if Has s (up 2 i) then
    next true (up 1 (up 2 i)) false 0 (t ++ [both (byte s (up 1 i)) (byte s (up 2 i))]) plus else panic) else panic)
      else if byte s i = 43 then next true (up 1 i) false 0 (t ++ [plus]) plus else if Has s i then next true (up 1 i) false 0 (t ++ [byte s i]) plus else panic) else panic) else done t good

/-- One pass of either loop. -/
def goStep (s : Text) (mode : BitVec 8) (s0 : Bool) (s1 : Int) (s2 : Bool) (s3 : Int) (s4 : Text) (s5 : BitVec 8) : S :=
  if s0 then goWrite next done panic good s s1 s4 s5
  else if s3 < (s.length : Int) then (if Has s s3 then (if byte s s3 = 37 then goPair next done panic bad s mode s1 s2 s3 else goByte next done panic bad s mode s1 s2 s3) else panic)
  else goBetween next done panic good s mode s1 s2

/-- Decide the conditions of a pass. -/
local macro "known_cases " "[" hs:ident,* "]" : tactic => do
  let ts ← hs.getElems.mapM fun h => `(tactic| first | simp only [eq_false $h] | simp only [eq_true $h])
  let more ← `(tactic| try simp only [not_true_eq_false, not_false_eq_true, ne_eq, decide_true, decide_false, if_true, if_false, true_and, false_and, and_true, and_false])
  `(tactic| ((try simp only [ne_eq]); $[$ts:tactic];*; $more:tactic))

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := RuleSplit.wrap x h

theorem drop_at {s t : Text} {c : BitVec 8} {i : Nat} (h : s.drop i = c :: t) : i < s.length ∧ byte s (i : Int) = c ∧ s.drop (i + 1) = t := by
  have l := congrArg List.length h
  rw [List.length_drop, List.length_cons] at l
  have g : s[i]? = some c := by rw [← List.head?_drop, h]; rfl
  exact ⟨by omega, by rw [byte, Int.toNat_natCast, g]; rfl, by rw [← List.drop_drop, h]; rfl⟩

theorem has {s : Text} {i : Nat} (h : i < s.length) : Has s (i : Int) := ⟨by omega, by omega⟩
theorem cuts {s : Text} {i j : Nat} (h : i ≤ j) (h' : j ≤ s.length) : Cuts s (i : Int) (j : Int) := ⟨by omega, by omega, by omega⟩
theorem up_eq {i : Nat} (h : i ≤ 72057594037927936) (k : Nat) (hk : k ≤ 3) : up k i = ((i + k : Nat) : Int) := by
  rw [up, wrap _ (by omega)]; omega

variable {s : Text} (size : s.length < 72057594037927936)

theorem short_eq {i : Nat} (h : i ≤ s.length) {d : S} : (if Cuts s i s.length then (if ((part s i s.length).length : Int) > 3 then (if 0 ≤ 0 ∧ 0 ≤ 3 ∧ 3 ≤ ((part s i s.length).length : Int) then d else panic)
    else d) else panic) = d := by
  rw [if_pos (cuts h (Nat.le_refl _))]
  split
  · rw [if_pos ⟨by omega, by omega, by omega⟩]
  · rfl

include size
theorem pair_end {mode : BitVec 8} {n : Int} {p : Bool} {i : Nat} (h : i < s.length) (h' : s.length ≤ i + 2) :
    goPair next done panic bad s mode n p i = done [] bad := by
  have u2 : up 2 i = _ := up_eq (i := i) (by omega) 2 (by omega)
  unfold goPair
  simp only [u2]
  rw [if_pos (by omega), short_eq panic (by omega)]

theorem pair_eq {mode a b : BitVec 8} {t : Text} {n : Int} {p : Bool} {i : Nat} (h : s.drop i = 37 :: a :: b :: t) :
    goPair next done panic bad s mode n p i = if badPair mode a b then done [] bad else next false (up 1 n) p ((i + 3 : Nat) : Int) [] 0 := by
  have ⟨l0, _, h1⟩ := drop_at h
  have ⟨l1, b1, h2⟩ := drop_at h1
  have ⟨l2, b2, _⟩ := drop_at h2
  have u1 : up 1 i = _ := up_eq (i := i) (by omega) 1 (by omega)
  have u2 : up 2 i = _ := up_eq (i := i) (by omega) 2 (by omega)
  have u3 : up 3 i = _ := up_eq (i := i) (by omega) 3 (by omega)
  have three : part s i ((i + 3 : Nat) : Int) = [37, a, b] := by
    rw [part, Int.toNat_natCast, Int.toNat_natCast, List.drop_take, h, show i + 3 - i = 3 by omega]; rfl
  have e (a b : BitVec 8) : both a b = pair a b := rfl
  have p25 : ([37, a, b] ≠ ([37, 50, 53] : Text)) = (¬ (a = 50 ∧ b = 53)) := by simp
  have c3 := cuts (s := s) (show i ≤ i + 3 by omega) (by omega)
  unfold goPair
  simp only [u1, u2, u3, show byte s ((i + 1 : Nat) : Int) = a from b1, show byte s ((i + 2 : Nat) : Int) = b from b2, e, three, p25, has l1,
    show Has s ((i + 2 : Nat) : Int) from has l2, c3, if_true]
  rw [if_neg (by omega), short_eq panic (by omega)]
  unfold badPair
  generalize next false (up 1 n) p ((i + 3 : Nat) : Int) [] 0 = x
  generalize done [] bad = y
  rcases Decidable.em (mode = 4) with m4 | m4 <;> rcases Decidable.em (mode = 8) with m8 | m8 <;> rcases Decidable.em (a = 50 ∧ b = 53) with q | q <;>
    rcases Decidable.em (digit a < 8) with d | d <;> rcases Decidable.em (pair a b = 32) with v | v <;>
    (known_cases [m4, m8, q, d, v]
     generalize escapes (pair a b) 4 = e, hex a = ha, hex b = hb
     cases ha <;> cases hb <;> cases e <;> rfl)

theorem byte_eq {mode c : BitVec 8} {t : Text} {n : Int} {p : Bool} {i : Nat} (h : s.drop i = c :: t) :
    goByte next done panic bad s mode n p i = if badByte mode c then done [] bad else next false n (if c = 43 then decide (mode = 32) else p) ((i + 1 : Nat) : Int) [] 0 := by
  have ⟨l0, b0, _⟩ := drop_at h
  have u1 : up 1 i = _ := up_eq (i := i) (by omega) 1 (by omega)
  unfold goByte
  simp only [u1, b0, has l0, cuts (s := s) (show i ≤ i + 1 by omega) (by omega), if_true]
  unfold badByte
  rcases Decidable.em (c = 43) with plus | plus <;> rcases Decidable.em (mode = 4) with m4 | m4 <;> rcases Decidable.em (mode = 8) with m8 | m8 <;>
    rcases Decidable.em (c < 128) with d | d <;>
    (known_cases [plus, m4, m8, d]
     generalize escapes c mode = e
     cases e <;> rfl)

theorem between_eq {mode : BitVec 8} {n : Nat} {p : Bool} (few : 3 * n ≤ s.length) :
    goBetween next done panic good s mode n p = if n = 0 ∧ p = false then done s good else next true 0 false 0 [] (if mode = 32 then 32 else 43) := by
  unfold goBetween
  simp only []
  rw [wrap (2 * n) (by omega), wrap ((s.length : Int) - 2 * n) (by omega)]
  simp only [show ((s.length : Int) - 2 * n < 0) = False from eq_false (by omega), show ((n : Int) = 0) = (n = 0) from propext Int.natCast_eq_zero, if_false]
  rcases Decidable.em (n = 0) with h | h <;> rcases Decidable.em (mode = 32) with m | m <;> (known_cases [h, m] <;> cases p <;> rfl)

omit size in
theorem step_write {mode : BitVec 8} {s1 s3 : Int} {s2 : Bool} {s4 : Text} {s5 : BitVec 8} :
    goStep next done panic good bad s mode true s1 s2 s3 s4 s5 = goWrite next done panic good s s1 s4 s5 := if_pos rfl
omit size in
theorem write_end {i : Nat} (h : s.length ≤ i) {t : Text} {plus : BitVec 8} : goWrite next done panic good s i t plus = done t good := by
  rw [goWrite, if_neg (by omega)]
theorem write_pair {a b : BitVec 8} {t : Text} {i : Nat} (h : s.drop i = 37 :: a :: b :: t) {r : Text} {plus : BitVec 8} :
    goWrite next done panic good s i r plus = next true ((i + 3 : Nat) : Int) false 0 (r ++ [pair a b]) plus := by
  have ⟨l0, b0, h1⟩ := drop_at h
  have ⟨l1, b1, h2⟩ := drop_at h1
  have ⟨l2, b2, _⟩ := drop_at h2
  have u1 : up 1 i = _ := up_eq (i := i) (by omega) 1 (by omega)
  have u2 : up 2 i = _ := up_eq (i := i) (by omega) 2 (by omega)
  have u3 : up 1 ((i + 2 : Nat) : Int) = _ := up_eq (i := i + 2) (by omega) 1 (by omega)
  unfold goWrite
  simp only [u1, u2, u3, b0, show byte s ((i + 1 : Nat) : Int) = a from b1, show byte s ((i + 2 : Nat) : Int) = b from b2, has l0, has l1,
    show Has s ((i + 2 : Nat) : Int) from has l2, if_true]
  rw [if_pos (by omega)]; rfl
theorem write_byte {c : BitVec 8} {t : Text} {i : Nat} (h : s.drop i = c :: t) (ne : c ≠ 37) {r : Text} {plus : BitVec 8} :
    goWrite next done panic good s i r plus = next true ((i + 1 : Nat) : Int) false 0 (r ++ [if c = 43 then plus else c]) plus := by
  have ⟨l0, b0, h1⟩ := drop_at h
  have u1 : up 1 i = _ := up_eq (i := i) (by omega) 1 (by omega)
  unfold goWrite
  simp only [u1, b0, has l0, if_true, if_neg ne]
  rw [if_pos (by omega)]
  split <;> rfl

variable {mode : BitVec 8} {run : Nat → Bool → Int → Bool → Int → Text → BitVec 8 → S}
  (goes : ∀ f s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5, goStep next done panic good bad s mode s0 s1 s2 s3 s4 s5 = next t0 t1 t2 t3 t4 t5 →
    run (f + 1) s0 s1 s2 s3 s4 s5 = run f t0 t1 t2 t3 t4 t5)
  (ends : ∀ f s0 s1 s2 s3 s4 s5 r e, goStep next done panic good bad s mode s0 s1 s2 s3 s4 s5 = done r e → run (f + 1) s0 s1 s2 s3 s4 s5 = done r e)
include goes ends

/-- The second loop. -/
theorem writes (k i : Nat) (h : s.length ≤ i + k) (fine : badEscape (s.drop i) mode = false) (r : Text) (f : Nat) (hf : k < f) :
    run f true i false 0 r (if mode = 32 then 32 else 43) = done (r ++ decoded (s.drop i) mode) good := by
  induction k using Nat.strongRecOn generalizing i r f with
  | ind k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    cases e : s.drop i with
    | nil =>
      have l : s.length ≤ i := List.drop_eq_nil_iff.mp e
      rw [show decoded [] mode = [] from rfl, List.append_nil]
      exact ends _ _ _ _ _ _ _ _ _ ((step_write ..).trans (write_end next done panic good l))
    | cons c t =>
      have ⟨l0, _, h1⟩ := drop_at e
      by_cases pc : c = 37
      · subst pc
        match t, e, h1 with
        | [], e, _ => rw [e] at fine; exact absurd fine (by simp [badEscape])
        | [_], e, _ => rw [e] at fine; exact absurd fine (by simp [badEscape])
        | a :: b :: t, e, h1 =>
          have ⟨l1, _, h2⟩ := drop_at h1
          have ⟨l2, _, h3⟩ := drop_at h2
          rw [e, bad_pair, Bool.or_eq_false_iff] at fine
          have h3 : s.drop (i + 3) = t := h3
          have := ih (k - 3) (by omega) (i + 3) (by omega) (by rw [h3]; exact fine.2) (r ++ [pair a b]) f (by omega)
          rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ ((step_write ..).trans (write_pair next done panic good size e)), this, h3, decoded_pair, List.append_assoc]; rfl
      · rw [e, bad_byte pc, Bool.or_eq_false_iff] at fine
        have := ih (k - 1) (by omega) (i + 1) (by omega) (by rw [h1]; exact fine.2) (r ++ [if c = 43 then (if mode = 32 then 32 else 43) else c]) f (by omega)
        rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ ((step_write ..).trans (write_byte next done panic good size e pc)), this, h1, decoded_byte pc, List.append_assoc]
        have same : (if c = 43 then (if mode = 32 then 32 else 43) else c) = if c = 43 ∧ mode = 32 then 32 else c := by
          by_cases a : c = 43 <;> by_cases b : mode = 32 <;> known_cases [a, b] <;> exact a.symm
        rw [same]; rfl

/-- The first loop, and then the second. While it has seen nothing to change, the text up to `i` stands for itself. -/
theorem reads (k i n : Nat) (p : Bool) (h : s.length ≤ i + k) (hi : i ≤ s.length) (few : 3 * n ≤ i) (query : p = true → mode = 32)
    (same : badEscape (s.drop i) mode = badEscape s mode) (plain : n = 0 → p = false → decoded s mode = s.take i ++ decoded (s.drop i) mode)
    (f : Nat) (hf : k + s.length + 1 < f) : run f false n p i [] 0 = done (unescaped s mode) (if badEscape s mode then bad else good) := by
  induction k using Nat.strongRecOn generalizing i n p f with
  | ind k ih =>
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    cases e : s.drop i with
    | nil =>
      have l : s.length ≤ i := List.drop_eq_nil_iff.mp e
      have fine : badEscape s mode = false := by rw [← same, e]; rfl
      have now : goStep next done panic good bad s mode false n p i [] 0 = _ :=
        (show _ = goBetween next done panic good s mode n p from by unfold goStep; rw [if_neg (by decide), if_neg (by omega)]).trans
          (between_eq next done panic good size (by omega))
      rw [unescaped, fine]
      simp only [Bool.false_eq_true, if_false]
      by_cases z : n = 0 ∧ p = false
      · rw [if_pos z] at now
        rw [plain z.1 z.2, e, List.take_of_length_le l]
        rw [show s ++ decoded [] mode = s from List.append_nil s]
        exact ends _ _ _ _ _ _ _ _ _ now
      · rw [if_neg z] at now
        rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ now]
        exact writes next done panic good bad size goes ends s.length 0 (by omega) fine [] f (by omega)
    | cons c t =>
      have ⟨l0, b0, h1⟩ := drop_at e
      have here : goStep next done panic good bad s mode false n p i [] 0 =
          if c = 37 then goPair next done panic bad s mode n p i else goByte next done panic bad s mode n p i := by
        unfold goStep; rw [if_neg (by decide), if_pos (by omega), if_pos (has l0), b0]
      have wrong (b : badEscape s mode = true) (now : goStep next done panic good bad s mode false n p i [] 0 = done [] bad) :
          run (f + 1) false n p i [] 0 = done (unescaped s mode) (if badEscape s mode then bad else good) := by
        rw [unescaped_bad b, if_pos b]; exact ends _ _ _ _ _ _ _ _ _ now
      by_cases pc : c = 37
      · subst pc
        rw [if_pos rfl] at here
        have short (h : s.length ≤ i + 2) (b : badEscape (s.drop i) mode = true) := wrong (by rw [← same, b]) (here.trans (pair_end next done panic bad size l0 h))
        match t, e, h1 with
        | [], e, _ => exact short (by have := congrArg List.length e; simp at this; omega) (by rw [e]; rfl)
        | [_], e, _ => exact short (by have := congrArg List.length e; simp at this; omega) (by rw [e]; rfl)
        | a :: b :: t, e, h1 =>
          have ⟨l1, _, h2⟩ := drop_at h1
          have ⟨l2, _, h3⟩ := drop_at h2
          have h3 : s.drop (i + 3) = t := h3
          rw [pair_eq next done panic bad size e] at here
          rw [e, bad_pair] at same
          by_cases w : badPair mode a b = true
          · rw [if_pos w] at here
            exact wrong (by rw [← same, w]; rfl) here
          · rw [if_neg w] at here
            rw [Bool.not_eq_true] at w
            rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ here, show up 1 (n : Int) = ((n + 1 : Nat) : Int) from up_eq (by omega) 1 (by omega)]
            exact ih (k - 3) (by omega) (i + 3) (n + 1) p (by omega) (by omega) (by omega) query (by rw [h3, ← same, w]; rfl) (by omega) f (by omega)
      · rw [if_neg pc, byte_eq next done panic bad size e] at here
        rw [e, bad_byte pc] at same
        by_cases w : badByte mode c = true
        · rw [if_pos w] at here
          exact wrong (by rw [← same, w]; rfl) here
        · rw [if_neg w] at here
          rw [Bool.not_eq_true] at w
          rw [goes _ _ _ _ _ _ _ _ _ _ _ _ _ here]
          refine ih (k - 1) (by omega) (i + 1) n _ (by omega) (by omega) (by omega) ?_ (by rw [h1, ← same, w]; rfl) ?_ f (by omega)
          · split
            · exact of_decide_eq_true
            · exact query
          · intro hn hp
            have keeps : p = false ∧ ¬ (c = 43 ∧ mode = 32) := by
              by_cases c43 : c = 43
              · rw [if_pos c43] at hp
                have m := of_decide_eq_false hp
                exact ⟨Bool.eq_false_iff.mpr fun h => m (query h), fun h => m h.2⟩
              · rw [if_neg c43] at hp; exact ⟨hp, fun h => c43 h.1⟩
            rw [plain hn keeps.1, e, decoded_byte pc, if_neg keeps.2, h1, List.take_succ, show s[i]? = some c by rw [← List.head?_drop, e]; rfl, List.append_assoc]
            rfl

/-- Go's unescape returns `unescaped`, and an error if `badEscape` says so. -/
theorem unescapes {whole : Nat → S} (starts : ∀ f, whole f = run f false 0 false 0 [] 0) (f : Nat) (hf : 2 * s.length + 2 ≤ f) :
    whole f = done (unescaped s mode) (if badEscape s mode then bad else good) := by
  rw [starts]
  exact reads next done panic good bad size goes ends s.length 0 0 false (by omega) (by omega) (by omega) (by simp) rfl (fun _ _ => rfl) f (by omega)
end

/-! ### Rules about the result -/

theorem error_none {s : Text} {mode : BitVec 8} : (escapeError s mode = 0) = (badEscape s mode = false) := by
  unfold escapeError; cases badEscape s mode <;> simp
theorem error_some {s : Text} {mode : BitVec 8} : (escapeError s mode = 255) = (badEscape s mode = true) := by
  unfold escapeError; cases badEscape s mode <;> simp
theorem absent_at {s : Text} {c : BitVec 8} (h : ∀ i : Nat, i < s.length → ((s[i]?).getD 0).toNat ≠ c.toNat) : c ∉ s := by
  intro m
  obtain ⟨i, l, e⟩ := List.mem_iff_getElem.mp m
  exact h i l (by rw [List.getElem?_eq_getElem l, Option.getD_some, e])
theorem either (s : Text) (mode : BitVec 8) : badEscape s mode = false ∨ (badEscape s mode = true ∧ unescaped s mode = []) := by
  cases h : badEscape s mode
  · exact .inl rfl
  · exact .inr ⟨rfl, unescaped_bad h⟩

def tryLearn (goal : MetaM Expr) (t : TacticM Syntax) : TacticM Bool := do
  let saved ← saveState
  try
    let m ← withMainContext do mkFreshExprSyntheticOpaqueMVar (← goal)
    let goals ← getGoals
    let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
    setGoals goals
    unless rest.isEmpty do throwError "open goals"
    learn (instantiateMVars m)
    return true
  catch _ => saved.restore; return false

/-- Say with `∈` whether a search found something, and whether there is an error. -/
macro "plain_searches" : tactic => `(tactic| try simp only [RuleSplit.index_self, RuleSplit.index_found, RuleSplit.index_missing, RuleSplit.index_is_missing, error_none, error_some,
  BitVec.ofNat_eq_ofNat, ge_iff_le, gt_iff_lt, ne_eq, Classical.not_not, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false] at *)

/-- Prove from what is known that there is an error, or none, or that a byte is not in a text. -/
macro "escape_known" : tactic => `(tactic| first
  | assumption
  | (plain_searches; first | done | assumption | (simp_all; done))
  | (refine absent_at ?_
     intro i known
     (try simp only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt] at *)
     (try seen_facts)
     (try simp only [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod] at *)
     omega))

/-- The bytes of a constant text. -/
def constant? (s : Expr) : MetaM (Option Text) := do
  let some (_, bytes) := s.listLit? | return none
  let values ← bytes.mapM fun b => getBitVecValue? b
  return values.mapM (·.map fun ⟨_, v⟩ => v.setWidth 8)

/-- Add what is known about each result. -/
elab "unescape_facts" : tactic => do
  let mut calls : Array (Expr × Expr) := #[]
  for e in ← allTerms do
    unless e.isAppOfArity ``unescaped 2 || e.isAppOfArity ``badEscape 2 do continue
    let (s, mode) := (e.appFn!.appArg!, e.appArg!)
    unless e.hasLooseBVars || calls.contains (s, mode) do calls := calls.push (s, mode)
  if calls.isEmpty then throwError "no result"
  for (s, mode) in calls do
    let e := mkApp2 (mkConst ``unescaped) s mode
    learn (return mkApp2 (mkConst ``unescaped_size) s mode)
    let mode? := (← withMainContext do getBitVecValue? mode).map fun ⟨_, v⟩ => v.setWidth 8
    if let (some text, some m) := (← withMainContext do constant? s, mode?) then
      let byte := mkApp (mkConst ``BitVec) (mkNatLit 8)
      let value ← (unescaped text m).foldrM (init := mkApp (mkConst ``List.nil [0]) byte) fun b l => return mkApp3 (mkConst ``List.cons [0]) byte (← mkNumeral byte b.toNat) l
      learn do mkExpectedTypeHint (← mkEqRefl value) (← mkEq e value)
      let b := toExpr (badEscape text m)
      learn do mkExpectedTypeHint (← mkEqRefl b) (← mkEq (mkApp2 (mkConst ``badEscape) s mode) b)
      continue
    let error (b : Bool) : MetaM Expr := mkEq (mkApp2 (mkConst ``badEscape) s mode) (toExpr b)
    let last : TacticM Expr := withMainContext do return ((← getLCtx).lastDecl.map (·.toExpr)).get!
    let lacks (c : Nat) : MetaM Expr := do
      return mkNot (← mkAppM ``Membership.mem #[s, ← mkNumeral (mkApp (mkConst ``BitVec) (mkNatLit 8)) c])
    -- What a search for `%` found may not be known here, so this can fail in one place and work in another.
    if ← tryLearn (lacks 37) `(tactic| escape_known) then
      let free ← last
      let free ← withMainContext do Term.exprToSyntax free
      if ← tryLearn (error false) `(tactic| first | exact fine_plain (by decide) (by decide) $free | assumption | escape_known) then
        discard <| tryLearn (mkEq e s) `(tactic| (
          refine unescaped_plain (by assumption) $free ?_
          first
          | (intro query; exact absurd query (by decide))
          | (intro; escape_known)))
        continue
    if ← tryLearn (error true) `(tactic| escape_known) then
      let h ← last
      learn (return mkApp3 (mkConst ``unescaped_bad) s mode h)
    else learn (return mkApp2 (mkConst ``either) s mode)

/-- The text is short enough. The rule can cut it or join it from others. -/
macro "unescape_fits" : tactic => `(tactic| first
  | omega
  | ((try library_facts)
     (try simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil])
     omega))

/-- Prove a goal about the text or the error. -/
macro "unescape_rule" : tactic => `(tactic| (
  plain_searches
  first
  | done
  | assumption
  | ((try unescape_facts)
     first
     | assumption
     | (simp_all; done)
     | grind)))

/-! ### Finding the function in a generated model -/

/-- Commands that show that the function `n` in a model is net/url's unescape.
A model has the error as a flag, or as its kind if the caller returns it. -/
def links (n : Name) : Command.CommandElabM (Array Syntax) := do
  let env ← getEnv
  let some (.ctorInfo result) := env.find? (n ++ `Step.done) | return #[]
  let #[impl, run, step, next, done, panic, written] := idents n #["implementation", "run", "step", "Step.next", "Step.done", "Step.panic", "written"] | return #[]
  let .forallE _ _ (.forallE _ error _ _) _ := result.type | return #[]
  let (good, bad, found, same) ← match error with
    | .const ``Bool _ => pure (← `(false), ← `(true), ← `(badEscape s mode), ← `(by generalize badEscape s mode = b; cases b <;> rfl))
    | .const E _ =>
      let some (.inductInfo { ctors := [mk], .. }) := env.find? E | return #[]
      let mk := mkIdent (`_root_ ++ mk)
      pure (← `($mk 0), ← `($mk 255), ← `($mk (escapeError s mode)), ← `(by unfold escapeError; generalize badEscape s mode = b; cases b <;> rfl))
    | _ => return #[]
  return #[← `(command|
    theorem $written (s : Text) (mode : BitVec 8) (size : s.length < 72057594037927936) (f : Nat) (hf : 2 * s.length + 2 ≤ f) :
        $impl s mode f = $done (unescaped s mode) $found := by
      have same : (if badEscape s mode then $bad else $good) = $found := $same
      rw [← same]
      refine unescapes $next $done $panic $good $bad size (run := $run s mode) ?_ ?_ (whole := $impl s mode) (fun _ => rfl) f hf
      · intro f s0 s1 s2 s3 s4 s5 t0 t1 t2 t3 t4 t5 h
        have h : $step s mode s0 s1 s2 s3 s4 s5 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 s3 s4 s5 r e h
        have h : $step s mode s0 s1 s2 s3 s4 s5 = _ := h
        rw [$run:ident, h])]

elab "link_unescape " n:ident : command => do linkFunction (← links n.getId)

end RuleUnescape
