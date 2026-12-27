/- time.ParseDuration ends without a panic, for the copy NS of it in a model. If it
   fails, the duration is 0. prove_duration.go puts the name of the copy in place of
   NS, puts this text in a namespace of its own, and adds rule_float_links.lean. -/
open RuleDuration
abbrev Text := List (BitVec 8)
theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := RuleSplit.wrap x h
theorem cut (s : Text) (i : Nat) : (s.take (Int.toNat (s.length : Int))).drop (Int.toNat (i : Int)) = s.drop i := by simp

namespace Lead
open NS.Callee0
theorem visit (s : Text) (short : s.length < 72057594037927936) (i : Nat) (v : BitVec 64) (inside : i ≤ s.length) :
    (i < s.length ∧ ∃ w, step s v i = .next w (i + 1 : Nat)) ∨ (∃ w, step s v i = .done w (s.drop i) false) ∨
    step s v i = .done 0 [] true := by
  unfold step
  by_cases more : i < s.length
  · have e : (1 + (i : Int)) = ((i + 1 : Nat) : Int) := by omega
    have c : (0 ≤ (i : Int) ∧ (i : Int) ≤ s.length ∧ (s.length : Int) ≤ s.length) := by omega
    rw [e, wrap _ (by omega), cut, if_pos (by omega), if_pos (by omega)]
    simp only [if_pos c]
    repeat' split
    all_goals first | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr rfl) | exact .inl ⟨more, _, rfl⟩
  · rw [if_neg (by omega), if_pos (by omega), cut]
    exact .inr (.inl ⟨_, rfl⟩)

theorem loop (s : Text) (short : s.length < 72057594037927936) (fuel i : Nat) (v : BitVec 64) (inside : i ≤ s.length)
    (enough : s.length - i < fuel) :
    (∃ w j, j ≤ s.length ∧ run s fuel v i = .done w (s.drop j) false) ∨ run s fuel v i = .done 0 [] true := by
  induction fuel generalizing i v with
  | zero => omega
  | succ f ih =>
    rw [run]
    rcases visit s short i v inside with ⟨more, w, h⟩ | ⟨w, h⟩ | h <;> rw [h]
    · exact ih _ _ more (by omega)
    · exact .inl ⟨_, i, inside, rfl⟩
    · exact .inr rfl
theorem more (s : Text) (f g : Nat) (v : BitVec 64) (i : Int) (le : f ≤ g) (h : run s f v i ≠ .exhausted) : run s g v i = run s f v i := by
  induction f generalizing g v i with
  | zero => exact absurd rfl h
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [run] at h ⊢
    rw [run]
    generalize step s v i = o at *
    cases o <;> first | rfl | exact ih _ _ _ (by omega) h
end Lead

/-- Bits that the model stores as a number of 64 bits. -/
theorem mul_bits {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) :
    (Vergo.Float64.mul a b).toNat = RuleFloat.Float.mul RuleFloat.Float.format64 m n := by
  rw [float64_mul, RuleFloat.Float64.toNat_mul, ha, hb]
theorem div_bits {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) :
    (Vergo.Float64.div a b).toNat = RuleFloat.Float.div RuleFloat.Float.format64 m n := by
  rw [float64_div, RuleFloat.Float64.toNat_div, ha, hb]
theorem ofInt_bits (v : Int) : (Vergo.Float64.ofInt v).toNat = RuleFloat.Float.ofInt RuleFloat.Float.format64 v := by
  rw [float64_ofInt]
  exact Nat.mod_eq_of_lt (RuleFloat.Float.ofInt_facts RuleFloat.Float.good64 v).2.1

/-- The product of the scale and ten. -/
theorem below_visit {v s : BitVec 64} {c : Nat} (h : Below v.toNat s.toNat) (hc : c ≤ 9) (fits : 10 * v.toNat + c ≤ 9223372036854775808) :
    Below (10 * v.toNat + c) (Vergo.Float64.mul s 4621819117588971520).toNat := by
  have n := below_next h hc fits
  have i := infE; have sg := signE
  have le := h.2.1
  obtain ⟨e, _, k⟩ := RuleFloat.Float.mul_signed RuleFloat.Float.good64 s.toNat 4621819117588971520
  rw [Nat.mod_eq_of_lt (show s.toNat < RuleFloat.Float.format64.sign by omega), Nat.mod_eq_of_lt (show 4621819117588971520 < RuleFloat.Float.format64.sign by omega)] at e k
  have lt := (k n.2.1).2 (by omega)
  rw [Nat.mod_eq_of_lt lt] at e
  rw [mul_bits rfl rfl, show (4621819117588971520 : BitVec 64).toNat = 4621819117588971520 from rfl, e]
  exact n

set_option exponentiation.threshold 2000 in
/-- The conversion of the fraction to nanoseconds. -/
theorem converts_bits {x s u : BitVec 64} (h : Below x.toNat s.toNat) (hu : u.toNat ≤ 4398046511104) :
    Vergo.Float64.Fits 0 18446744073709551615 (Vergo.Float64.mul (Vergo.Float64.ofInt (x.toNat : Int))
      (Vergo.Float64.div (Vergo.Float64.ofInt (u.toNat : Int)) s)) := by
  have c := converts h hu
  rw [← mul_bits (ofInt_bits _) (div_bits (ofInt_bits _) rfl)] at c
  exact c

namespace Fraction
open NS.Callee1
theorem visit (s : Text) (short : s.length < 72057594037927936) (i : Nat) (v z : BitVec 64) (o : Bool) (inside : i ≤ s.length)
    (b : Below v.toNat z.toNat) :
    (i < s.length ∧ ∃ w y p, Below w.toNat y.toNat ∧ step s v z i o = .next w y (i + 1 : Nat) p) ∨ step s v z i o = .done v z (s.drop i) := by
  unfold step
  by_cases more : i < s.length
  · have e : (1 + (i : Int)) = ((i + 1 : Nat) : Int) := by omega
    have c : (0 ≤ (i : Int) ∧ (i : Int) ≤ s.length ∧ (s.length : Int) ≤ s.length) := by omega
    rw [e, wrap _ (by omega), cut, if_pos (by omega), if_pos (by omega)]
    simp only [if_pos c]
    generalize (s[(i : Int).toNat]?).getD 0 = d
    split
    · exact .inr rfl
    split
    · exact .inr rfl
    split
    · exact .inl ⟨more, _, _, _, b, rfl⟩
    split
    · exact .inl ⟨more, _, _, _, b, rfl⟩
    split
    · exact .inl ⟨more, _, _, _, b, rfl⟩
    · next lo hi _ small fits =>
      refine .inl ⟨more, _, _, _, ?_, rfl⟩
      simp only [BitVec.lt_def, gt_iff_lt, BitVec.reduceToNat] at lo hi small fits
      have hd := d.isLt
      have value : (v * 10 + BitVec.ofNat 64 d.toNat - 48).toNat = 10 * v.toNat + (d.toNat - 48) := by
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.reduceToNat]
        omega
      rw [value] at fits ⊢
      exact below_visit b (by omega) (by omega)
  · rw [if_neg (by omega), if_pos (by omega), cut]
    exact .inr rfl

theorem loop (s : Text) (short : s.length < 72057594037927936) (fuel i : Nat) (v z : BitVec 64) (o : Bool) (inside : i ≤ s.length)
    (b : Below v.toNat z.toNat) (enough : s.length - i < fuel) :
    ∃ w y j, j ≤ s.length ∧ Below w.toNat y.toNat ∧ run s fuel v z i o = .done w y (s.drop j) := by
  induction fuel generalizing i v z o with
  | zero => omega
  | succ f ih =>
    rw [run]
    rcases visit s short i v z o inside b with ⟨more, w, y, p, k, h⟩ | h <;> rw [h]
    · exact ih _ _ _ _ more k (by omega)
    · exact ⟨_, _, i, inside, b, rfl⟩
theorem more (s : Text) (f g : Nat) (v z : BitVec 64) (i : Int) (o : Bool) (le : f ≤ g) (h : run s f v z i o ≠ .exhausted) : run s g v z i o = run s f v z i o := by
  induction f generalizing g v z i o with
  | zero => exact absurd rfl h
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [run] at h ⊢
    rw [run]
    generalize step s v z i o = o at *
    cases o <;> first | rfl | exact ih _ _ _ _ _ (by omega) h
end Fraction


namespace Quote
open NS.Callee2
abbrev char := NS.Callee2.Callee0.implementation

theorem char_length (r : Int) :
    (char r).length ≤ 4 ∧ (0 ≤ r → r < 65536 → (char r).length ≤ 3) ∧
    (0 ≤ r → r < 2048 → (char r).length ≤ 2) ∧ (0 ≤ r → r < 128 → (char r).length ≤ 1) := by
  unfold char NS.Callee2.Callee0.implementation
  unfold NS.Callee2.Callee0.Callee0.implementation
  by_cases a : 0 ≤ r <;> by_cases b : r < 128 <;> by_cases c : r < 2048 <;> by_cases d : r < 55296 <;>
    by_cases e : 57344 ≤ r <;> by_cases f : r < 65536 <;> by_cases g : r ≤ 1114111 <;> try omega
  all_goals simp (disch := omega) only [if_pos, if_neg, List.length_append, List.length_cons, List.length_nil]
  all_goals omega

/-- The next character of a string, and how long it is once it is written again. -/
theorem rune (s : Text) (i : Nat) (more : i < s.length) :
    ∃ (r : Int) (n w : Nat), Vergo.runeAt s i = r ∧ Vergo.nextOffset s i = (n : Int) ∧ ((char (Vergo.runeAt s i)).length : Int) = w ∧
      i + 1 ≤ n ∧ n ≤ s.length ∧ w ≤ 4 ∧ (r ≠ 65533 → i + w ≤ s.length) := by
  have hd : 0 < (s.drop i).length := by rw [List.length_drop]; omega
  have e1 : Vergo.runeAt s i = (RuleText.decode (s.drop i)).1 := by
    show (if (i : Int) < 0 then _ else _) = _
    rw [if_neg (by omega)]; rfl
  have e2 : Vergo.nextOffset s i = i + (RuleText.decode (s.drop i)).2 := by
    show (if (i : Int) < 0 then _ else _) = _
    rw [if_neg (by omega)]; rfl
  have size := RuleRune.decode_size _ hd
  have c := char_length (Vergo.runeAt s i)
  refine ⟨_, i + (RuleText.decode (s.drop i)).2, _, rfl, by rw [e2]; omega, rfl, by omega, by rw [List.length_drop] at size; omega, c.1, ?_⟩
  rw [e1] at c ⊢
  rw [List.length_drop] at size
  have d := RuleRune.decode_nth _ hd
  generalize RuleText.decode (s.drop i) = p at *
  have l0 := RuleRune.nth_lt (s.drop i) 0
  intro ne
  repeat' split at d
  all_goals (subst d; simp only [] at *; omega)

/-- What holds at each visit of the loop, and how many visits are left at most. -/
def Inv (n : Nat) (inside : Bool) (j next start width : Int) (left : Nat) : Prop :=
  0 ≤ next ∧ next ≤ n ∧
  if inside then 0 ≤ j ∧ 0 ≤ start ∧ start + width ≤ n ∧ j ≤ max width 0 ∧ width ≤ 4 ∧ (left : Int) = 6 * (n - next) + (max width 0 - j) + 2
  else (left : Int) = 6 * (n - next) + 1

theorem visit (s out : Text) (short : s.length < 72057594037927936) (inside : Bool) (j next start width : Int) (left : Nat)
    (h : Inv s.length inside j next start width left) :
    (∃ r, step s inside out j next start width = .done r) ∨
    ∃ inside' out' j' next' start' width' left', left' < left ∧ Inv s.length inside' j' next' start' width' left' ∧
      step s inside out j next start width = .next inside' out' j' next' start' width' := by
  obtain ⟨n0, n1, h⟩ := h
  unfold step
  cases inside
  · rw [if_neg (by decide)]
    rw [if_neg (by decide)] at h
    by_cases more : next < s.length
    · rw [if_pos more]
      obtain ⟨i, rfl⟩ : ∃ i : Nat, next = i := ⟨next.toNat, by omega⟩
      obtain ⟨r, n, w, er, en, ew, a, b, c, d⟩ := rune s i (by omega)
      rw [← er] at d
      rw [ew, en]
      right
      rw [wrap _ (by omega), wrap _ (by omega)]
      repeat' split
      all_goals first
        | omega
        | (refine ⟨_, _, _, _, _, _, 6 * (s.length - n) + 6, by omega, ⟨by omega, by omega, ?_⟩, rfl⟩; rw [if_pos rfl]; omega)
        | (refine ⟨_, _, _, _, _, _, 6 * (s.length - n) + w + 2, by omega, ⟨by omega, by omega, ?_⟩, rfl⟩; rw [if_pos rfl]; omega)
        | (refine ⟨_, _, _, _, _, _, 6 * (s.length - n) + 5, by omega, ⟨by omega, by omega, ?_⟩, rfl⟩; rw [if_pos rfl]; omega)
        | (refine ⟨_, _, _, _, _, _, 6 * (s.length - n) + 3, by omega, ⟨by omega, by omega, ?_⟩, rfl⟩; rw [if_pos rfl]; omega)
        | (refine ⟨_, _, _, _, _, _, 6 * (s.length - n) + 1, by omega, ⟨by omega, by omega, ?_⟩, rfl⟩; rw [if_neg (by decide)]; omega)
    · rw [if_neg more]; exact .inl ⟨_, rfl⟩
  · rw [if_pos rfl]
    rw [if_pos rfl] at h
    right
    by_cases more : j < width
    · rw [if_pos more, wrap _ (by omega), wrap _ (by omega)]
      generalize (s[(start + j).toNat]?).getD 0 = d
      have hi : (BitVec.ofNat 64 (d >>> 4).toNat).toInt < 16 ∧ 0 ≤ (BitVec.ofNat 64 (d >>> 4).toNat).toInt := by
        revert d; decide +kernel
      have lo : (BitVec.ofNat 64 (d &&& 15).toNat).toInt < 16 ∧ 0 ≤ (BitVec.ofNat 64 (d &&& 15).toNat).toInt := by
        revert d; decide +kernel
      rw [if_pos (by omega), if_pos (by simp only [List.length_cons, List.length_nil]; omega), if_pos (by omega),
        if_pos (by simp only [List.length_cons, List.length_nil]; omega)]
      exact ⟨_, _, _, _, _, _, left - 1, by omega, ⟨n0, n1, by rw [if_pos rfl]; omega⟩, rfl⟩
    · rw [if_neg more]
      exact ⟨_, _, _, _, _, _, 6 * (s.length - next.toNat) + 1, by omega, ⟨n0, n1, by rw [if_neg (by decide)]; omega⟩, rfl⟩

theorem loop (s out : Text) (short : s.length < 72057594037927936) (fuel : Nat) (inside : Bool) (j next start width : Int) (left : Nat)
    (h : Inv s.length inside j next start width left) (enough : left < fuel) :
    ∃ r, run s fuel inside out j next start width = .done r := by
  induction fuel generalizing out inside j next start width left with
  | zero => omega
  | succ f ih =>
    rw [run]
    rcases visit s out short inside j next start width left h with ⟨r, e⟩ | ⟨_, _, _, _, _, _, l, less, k, e⟩ <;> rw [e]
    · exact ⟨r, rfl⟩
    · exact ih _ _ _ _ _ _ l k (by omega)

theorem ends (s : Text) (short : s.length < 72057594037927936) (fuel : Nat) (enough : 6 * s.length + 1 < fuel) :
    ∃ r, NS.Callee2.implementation s fuel = .done r := by
  unfold NS.Callee2.implementation entry
  rw [wrap _ (by omega), if_pos (by omega), if_pos (by decide), if_pos (by decide)]
  exact loop s _ short fuel false 0 0 0 0 (6 * s.length + 1) ⟨by omega, by omega, by rw [if_neg (by decide)]; omega⟩ enough
theorem more (s : Text) (f g : Nat) (a : Bool) (out : Text) (b c d e : Int) (le : f ≤ g) (h : run s f a out b c d e ≠ .exhausted) : run s g a out b c d e = run s f a out b c d e := by
  induction f generalizing g a out b c d e with
  | zero => exact absurd rfl h
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [run] at h ⊢
    rw [run]
    generalize step s a out b c d e = o at *
    cases o <;> first | rfl | exact ih _ _ _ _ _ _ _ (by omega) h
end Quote
def isUnit : List (BitVec 8) → Bool := (fun key : List (BitVec 8) => (if key = ([110, 115] : List (BitVec 8)) then true else if key = ([117, 115] : List (BitVec 8)) then true else if key = ([194, 181, 115] : List (BitVec 8)) then true else if key = ([206, 188, 115] : List (BitVec 8)) then true else if key = ([109, 115] : List (BitVec 8)) then true else if key = ([115] : List (BitVec 8)) then true else if key = ([109] : List (BitVec 8)) then true else if key = ([104] : List (BitVec 8)) then true else false : Bool))
def unitOf : List (BitVec 8) → BitVec 64 := (fun key : List (BitVec 8) => (if key = ([110, 115] : List (BitVec 8)) then 1 else if key = ([117, 115] : List (BitVec 8)) then 1000 else if key = ([194, 181, 115] : List (BitVec 8)) then 1000 else if key = ([206, 188, 115] : List (BitVec 8)) then 1000 else if key = ([109, 115] : List (BitVec 8)) then 1000000 else if key = ([115] : List (BitVec 8)) then 1000000000 else if key = ([109] : List (BitVec 8)) then 60000000000 else if key = ([104] : List (BitVec 8)) then 3600000000000 else 0 : BitVec 64))
namespace Parse
open NS
/- Two calls with enough fuel return the same. -/
theorem same_lead {s : Text} {a b : Nat} (short : s.length < 72057594037927936) (ha : s.length < a) (hb : s.length < b) :
    ran0 (NS.Callee0.implementation s a) = ran0 (NS.Callee0.implementation s b) := by
  have go {a b : Nat} (le : a ≤ b) (ha : s.length < a) : NS.Callee0.implementation s b = NS.Callee0.implementation s a := by
    refine Lead.more s a b 0 ((0 : Nat) : Int) le ?_
    rcases Lead.loop s short a 0 0 (by omega) (by omega) with ⟨w, j, _, h⟩ | h <;> rw [h] <;> nofun
  rcases Nat.le_total a b with h | h
  · rw [go h ha]
  · rw [go h hb]
theorem same_fraction {s : Text} {a b : Nat} (short : s.length < 72057594037927936) (ha : s.length < a) (hb : s.length < b) :
    ran1 (NS.Callee1.implementation s a) = ran1 (NS.Callee1.implementation s b) := by
  have go {a b : Nat} (le : a ≤ b) (ha : s.length < a) : NS.Callee1.implementation s b = NS.Callee1.implementation s a := by
    refine Fraction.more s a b 0 4607182418800017408 ((0 : Nat) : Int) false le ?_
    obtain ⟨w, y, j, _, _, h⟩ := Fraction.loop s short a 0 0 4607182418800017408 false (by omega) below_start (by omega)
    rw [h]; nofun
  rcases Nat.le_total a b with h | h
  · rw [go h ha]
  · rw [go h hb]
theorem same_quote {s : Text} {a b : Nat} (short : s.length < 72057594037927936) (ha : 6 * s.length + 1 < a) (hb : 6 * s.length + 1 < b) :
    ran2 (NS.Callee2.implementation s a) = ran2 (NS.Callee2.implementation s b) := by
  have go {a b : Nat} (le : a ≤ b) (ha : 6 * s.length + 1 < a) : NS.Callee2.implementation s b = NS.Callee2.implementation s a := by
    obtain ⟨r, h⟩ := Quote.ends s short a ha
    unfold NS.Callee2.implementation at h ⊢
    generalize NS.Callee2.entry s = o at *
    cases o <;> first | rfl | exact Quote.more s a b _ _ _ _ _ _ le (fun e => nomatch (e.symm.trans h : NS.Callee2.Step.exhausted = .done r))
  rcases Nat.le_total a b with h | h
  · rw [go h ha]
  · rw [go h hb]

/-- What happens after the unit of a number was read. -/
def finish (budget : Nat) (s1 : Text) (s2 : BitVec 64) (s3 : Int) (s4 : Bool) (s5 s6 s7 : BitVec 64) : NS.Step :=
  (if s3 = 0 then (.done (0 : Int) true) else (if 0 ≤ 0 ∧ 0 ≤ s3 ∧ s3 ≤ (s1.length : Int) then (if 0 ≤ s3 ∧ s3 ≤ (s1.length : Int) ∧ (s1.length : Int) ≤ (s1.length : Int) then (if (isUnit ((s1.take (Int.toNat s3)).drop (Int.toNat 0))) then (if (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))) ≠ 0 then (if s5 > (9223372036854775808 / (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0)))) then (.done (0 : Int) true) else (if s6 > 0 then (if Vergo.Float64.Fits (0) 18446744073709551615 (Vergo.Float64.mul (Vergo.Float64.ofInt (s6.toNat : Int)) (Vergo.Float64.div (Vergo.Float64.ofInt ((unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))).toNat : Int)) s7)) then (if ((s5 * (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0)))) + (BitVec.ofInt 64 (Vergo.Float64.truncate (Vergo.Float64.mul (Vergo.Float64.ofInt (s6.toNat : Int)) (Vergo.Float64.div (Vergo.Float64.ofInt ((unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))).toNat : Int)) s7))))) > 9223372036854775808 then (.done (0 : Int) true) else (if (s2 + ((s5 * (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0)))) + (BitVec.ofInt 64 (Vergo.Float64.truncate (Vergo.Float64.mul (Vergo.Float64.ofInt (s6.toNat : Int)) (Vergo.Float64.div (Vergo.Float64.ofInt ((unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))).toNat : Int)) s7)))))) > 9223372036854775808 then (.done (0 : Int) true) else (.next false ((s1.take (Int.toNat (s1.length : Int))).drop (Int.toNat s3)) (s2 + ((s5 * (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0)))) + (BitVec.ofInt 64 (Vergo.Float64.truncate (Vergo.Float64.mul (Vergo.Float64.ofInt (s6.toNat : Int)) (Vergo.Float64.div (Vergo.Float64.ofInt ((unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))).toNat : Int)) s7)))))) 0 s4 0 0 (0 /- 0 -/ : BitVec 64)))) else .panic) else (if (s2 + (s5 * (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))))) > 9223372036854775808 then (.done (0 : Int) true) else (.next false ((s1.take (Int.toNat (s1.length : Int))).drop (Int.toNat s3)) (s2 + (s5 * (unitOf ((s1.take (Int.toNat s3)).drop (Int.toNat 0))))) 0 s4 0 0 (0 /- 0 -/ : BitVec 64))))) else .panic) else (Vergo.Run.bind (ran2 (_root_.NS.Callee2.implementation ((s1.take (Int.toNat s3)).drop (Int.toNat 0)) budget)) (fun q => (.done (0 : Int) true)) .panic .exhausted)) else .panic) else .panic))
/-- What happens after the digits before the point were read. -/
def fraction (budget : Nat) (s1 : Text) (s2 : BitVec 64) (s4 : Bool) : BitVec 64 × Text × Bool → NS.Step :=
  (fun q => (if q.2.2 ≠ false then (.done (0 : Int) true) else (if q.2.1 ≠ ([] : List (BitVec 8)) then (if 0 ≤ 0 ∧ 0 < (q.2.1.length : Int) then (if ((q.2.1[(Int.toNat 0)]?).getD 0) = 46 then (if 0 ≤ 1 ∧ 1 ≤ (q.2.1.length : Int) ∧ (q.2.1.length : Int) ≤ (q.2.1.length : Int) then (Vergo.Run.bind (ran1 (_root_.NS.Callee1.implementation ((q.2.1.take (Int.toNat (q.2.1.length : Int))).drop (Int.toNat 1)) budget)) (fun p => (if (s1.length : Int) ≠ (q.2.1.length : Int) then (.next true p.2.2 s2 0 s4 q.1 p.1 p.2.1) else (if (((q.2.1.take (Int.toNat (q.2.1.length : Int))).drop (Int.toNat 1)).length : Int) ≠ (p.2.2.length : Int) then (.next true p.2.2 s2 0 s4 q.1 p.1 p.2.1) else (.done (0 : Int) true)))) .panic .exhausted) else .panic) else (if (s1.length : Int) ≠ (q.2.1.length : Int) then (.next true q.2.1 s2 0 s4 q.1 0 (4607182418800017408 /- 1 -/ : BitVec 64)) else (if false then (.next true q.2.1 s2 0 s4 q.1 0 (4607182418800017408 /- 1 -/ : BitVec 64)) else (.done (0 : Int) true)))) else .panic) else (if (s1.length : Int) ≠ (q.2.1.length : Int) then (.next true q.2.1 s2 0 s4 q.1 0 (4607182418800017408 /- 1 -/ : BitVec 64)) else (if false then (.next true q.2.1 s2 0 s4 q.1 0 (4607182418800017408 /- 1 -/ : BitVec 64)) else (.done (0 : Int) true))))))
/-- What happens at the start of a number. -/
def number (budget : Nat) (s1 : Text) (s2 : BitVec 64) (s4 : Bool) : NS.Step :=
  (Vergo.Run.bind (ran0 (_root_.NS.Callee0.implementation s1 budget)) (fraction budget s1 s2 s4) .panic .exhausted)
theorem step_eq (s_ : Text) (budget : Nat) (s0 : Bool) (s1 : Text) (s2 : BitVec 64) (s3 : Int) (s4 : Bool) (s5 s6 s7 : BitVec 64) :
    NS.step s_ budget s0 s1 s2 s3 s4 s5 s6 s7 =
  (if s0 then (if s3 < (s1.length : Int) then (if 0 ≤ s3 ∧ s3 < (s1.length : Int) then (if ((s1[s3.toNat]?).getD 0) = 46 then (finish budget s1 s2 s3 s4 s5 s6 s7) else (if 48 ≤ ((s1[s3.toNat]?).getD 0) then (if ((s1[s3.toNat]?).getD 0) ≤ 57 then (finish budget s1 s2 s3 s4 s5 s6 s7) else (.next true s1 s2 (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 s6 s7)) else (.next true s1 s2 (BitVec.ofInt 64 (1 + s3)).toInt s4 s5 s6 s7))) else .panic) else (finish budget s1 s2 s3 s4 s5 s6 s7)) else (if s1 ≠ ([] : List (BitVec 8)) then (if 0 ≤ 0 ∧ 0 < (s1.length : Int) then (if ((s1[(Int.toNat 0)]?).getD 0) = 46 then (number budget s1 s2 s4) else (if 0 ≤ 0 ∧ 0 < (s1.length : Int) then (if 48 ≤ ((s1[(Int.toNat 0)]?).getD 0) then (if 0 ≤ 0 ∧ 0 < (s1.length : Int) then (if ((s1[(Int.toNat 0)]?).getD 0) ≤ 57 then (number budget s1 s2 s4) else (.done (0 : Int) true)) else .panic) else (.done (0 : Int) true)) else .panic)) else .panic) else (if s4 then (.done (BitVec.ofInt 64 ((0 : Int) - (BitVec.ofNat 64 s2.toNat).toInt)).toInt false) else (if s2 > 9223372036854775807 then (.done (0 : Int) true) else (.done (BitVec.ofNat 64 s2.toNat).toInt false))))) := rfl

theorem units (key : Text) : (isUnit key = true → 0 < (unitOf key).toNat) ∧ (unitOf key).toNat ≤ 4398046511104 := by
  unfold isUnit unitOf
  repeat' split
  all_goals first | (refine ⟨fun _ => ?_, ?_⟩ <;> decide) | (refine ⟨fun h => ?_, by decide⟩; exact absurd h (by decide))

theorem ran_quote {s : Text} {budget : Nat} (short : s.length < 72057594037927936) (enough : 6 * s.length + 1 < budget) :
    ∃ r, ran2 (NS.Callee2.implementation s budget) = .done r := by
  obtain ⟨r, h⟩ := Quote.ends s short budget enough
  exact ⟨r, by rw [h]; rfl⟩
theorem ran_lead {s : Text} {budget : Nat} (short : s.length < 72057594037927936) (enough : s.length < budget) :
    ∃ w t e, t.length ≤ s.length ∧ ran0 (NS.Callee0.implementation s budget) = .done (w, t, e) := by
  rcases Lead.loop s short budget 0 0 (by omega) (by omega) with ⟨w, j, _, h⟩ | h
  · refine ⟨w, s.drop j, false, by simp, ?_⟩
    unfold NS.Callee0.implementation NS.Callee0.entry
    show ran0 (NS.Callee0.run s budget 0 ((0 : Nat) : Int)) = _
    rw [h]; rfl
  · refine ⟨0, [], true, by simp, ?_⟩
    unfold NS.Callee0.implementation NS.Callee0.entry
    show ran0 (NS.Callee0.run s budget 0 ((0 : Nat) : Int)) = _
    rw [h]; rfl
theorem ran_fraction {s : Text} {budget : Nat} (short : s.length < 72057594037927936) (enough : s.length < budget) :
    ∃ w y t, t.length ≤ s.length ∧ Below w.toNat y.toNat ∧ ran1 (NS.Callee1.implementation s budget) = .done (w, y, t) := by
  obtain ⟨w, y, j, _, b, h⟩ := Fraction.loop s short budget 0 0 4607182418800017408 false (by omega) below_start (by omega)
  refine ⟨w, y, s.drop j, by simp, b, ?_⟩
  unfold NS.Callee1.implementation NS.Callee1.entry
  show ran1 (NS.Callee1.run s budget 0 4607182418800017408 ((0 : Nat) : Int) false) = _
  rw [h]; rfl

/-- What holds at each visit, and how many visits are left at most. -/
def Inv (n : Nat) (inside : Bool) (rest : Text) (i : Int) (f z : BitVec 64) (left : Nat) : Prop :=
  rest.length ≤ n ∧
  if inside then 0 ≤ i ∧ i ≤ rest.length ∧ Below f.toNat z.toNat ∧ (left : Int) = 3 * rest.length - i + 1
  else left = 3 * rest.length + 2

/-- A result, or a later visit. An error comes with the duration 0. -/
def Goes (n left : Nat) (o : NS.Step) : Prop :=
  (∃ d e, o = .done d e ∧ Known d e) ∨
  ∃ inside rest d i neg v f z left', left' < left ∧ Inv n inside rest i f z left' ∧ o = .next inside rest d i neg v f z

theorem finish_goes {n budget : Nat} (short : n < 72057594037927936) (enough : 6 * n + 1 < budget) {rest : Text} {d : BitVec 64} {i : Int} {neg : Bool} {v f z : BitVec 64} {left : Nat}
    (h : Inv n true rest i f z left) : Goes n left (finish budget rest d i neg v f z) := by
  obtain ⟨le, h⟩ := h
  rw [if_pos rfl] at h
  obtain ⟨i0, i1, b, count⟩ := h
  have fail : Goes n left (.done 0 true) := .inl ⟨0, true, rfl, known_error⟩
  have go (d : BitVec 64) (more : i ≠ 0) : Goes n left (.next false ((rest.take (Int.toNat (rest.length : Int))).drop (Int.toNat i)) d 0 neg 0 0 (0 : BitVec 64)) := by
    refine .inr ⟨_, _, _, _, _, _, _, _, 3 * (rest.length - i.toNat) + 2, by omega, ⟨?_, ?_⟩, rfl⟩
    · simp only [List.length_drop, List.length_take]; omega
    · rw [if_neg (by decide)]; simp only [List.length_drop, List.length_take]; omega
  unfold finish
  by_cases more : i = 0
  · rw [if_pos more]; exact fail
  rw [if_neg more, if_pos (by omega), if_pos (by omega)]
  generalize hu : (rest.take (Int.toNat i)).drop (Int.toNat 0) = u
  have ul : u.length ≤ n := by rw [← hu]; simp only [List.length_drop, List.length_take]; omega
  obtain ⟨some, small⟩ := units u
  by_cases known : isUnit u = true
  · have pos := some known
    rw [if_pos known, if_pos (by intro e; rw [e] at pos; exact absurd pos (by decide)), if_pos (converts_bits b small)]
    have each {p : Prop} [Decidable p] {a b : NS.Step} (ha : Goes n left a) (hb : Goes n left b) : Goes n left (if p then a else b) := by
      split <;> assumption
    exact each fail (each (each fail (each fail (go _ more))) (each fail (go _ more)))
  · rw [if_neg known]
    obtain ⟨r, e⟩ := ran_quote (s := u) (budget := budget) (by omega) (by omega)
    rw [e]
    exact fail

theorem number_goes {n budget : Nat} (short : n < 72057594037927936) (enough : 6 * n + 1 < budget) {rest : Text} {d : BitVec 64} {neg : Bool} {left : Nat}
    (le : rest.length ≤ n) (count : left = 3 * rest.length + 2) : Goes n left (number budget rest d neg) := by
  have fail : Goes n left (.done 0 true) := .inl ⟨0, true, rfl, known_error⟩
  have go (t : Text) (d v f z : BitVec 64) (tl : t.length ≤ rest.length) (b : Below f.toNat z.toNat) : Goes n left (.next true t d 0 neg v f z) :=
    .inr ⟨_, _, _, _, _, _, _, _, 3 * t.length + 1, by omega, ⟨by omega, by rw [if_pos rfl]; exact ⟨by omega, by omega, b, by omega⟩⟩, rfl⟩
  obtain ⟨w, t, e, tl, h⟩ := ran_lead (s := rest) (budget := budget) (by omega) (by omega)
  unfold number
  rw [h]
  show Goes n left (fraction budget rest d neg (w, t, e))
  unfold fraction
  simp only []
  split
  · exact fail
  split
  · next ne =>
    have : 0 < t.length := List.length_pos_iff.2 ne
    rw [if_pos (by omega)]
    split
    · rw [if_pos (by omega)]
      obtain ⟨x, y, u, ul, b, h⟩ := ran_fraction (s := (t.take (Int.toNat (t.length : Int))).drop (Int.toNat 1)) (budget := budget) (by simp only [List.length_drop, List.length_take]; omega) (by simp only [List.length_drop, List.length_take]; omega)
      rw [h]
      have : u.length ≤ rest.length := by simp only [List.length_drop, List.length_take] at ul; omega
      show Goes n left (if _ then _ else _)
      repeat' split
      all_goals first | exact fail | exact go _ _ _ _ _ this b
    · repeat' split
      all_goals first | exact fail | exact go _ _ _ _ _ tl below_start
  · repeat' split
    all_goals first | exact fail | exact go _ _ _ _ _ tl below_start

theorem visit (s : Text) {n budget : Nat} (short : n < 72057594037927936) (enough : 6 * n + 1 < budget) (inside : Bool) (rest : Text) (d : BitVec 64) (i : Int) (neg : Bool) (v f z : BitVec 64) (left : Nat)
    (h : Inv n inside rest i f z left) : Goes n left (step s budget inside rest d i neg v f z) := by
  rw [step_eq]
  cases inside
  · rw [if_neg (by decide)]
    have h' := h
    obtain ⟨le, h⟩ := h
    rw [if_neg (by decide)] at h
    split
    · next ne =>
      have : 0 < rest.length := List.length_pos_iff.2 ne
      simp only [if_pos (show 0 ≤ 0 ∧ 0 < (rest.length : Int) by omega)]
      repeat' split
      all_goals first | exact number_goes short enough le h | exact .inl ⟨0, true, rfl, known_error⟩
    · repeat' split
      all_goals first | exact .inl ⟨0, true, rfl, known_error⟩ | exact .inl ⟨_, false, rfl, known_time _⟩
  · rw [if_pos rfl]
    have fin := finish_goes (d := d) (neg := neg) (v := v) short enough h
    obtain ⟨le, h⟩ := h
    rw [if_pos rfl] at h
    split
    · next more =>
      rw [if_pos (by omega), wrap _ (by omega)]
      have on : Goes n left (.next true rest d (1 + i) neg v f z) :=
        .inr ⟨_, _, _, _, _, _, _, _, left - 1, by omega, ⟨le, by rw [if_pos rfl]; exact ⟨by omega, by omega, h.2.2.1, by omega⟩⟩, rfl⟩
      repeat' split
      all_goals first | exact fin | exact on
    · exact fin

/- The fuel for its calls does not change what a visit does. -/
theorem same_finish {n a b : Nat} (short : n < 72057594037927936) (ha : 6 * n + 1 < a) (hb : 6 * n + 1 < b) {rest : Text} (le : rest.length ≤ n)
    (d : BitVec 64) (i : Int) (neg : Bool) (v f z : BitVec 64) : finish a rest d i neg v f z = finish b rest d i neg v f z := by
  have l : ((rest.take (Int.toNat i)).drop (Int.toNat 0)).length ≤ n := by simp only [List.length_drop, List.length_take]; omega
  unfold finish
  rw [same_quote (a := a) (b := b) (by omega) (by omega) (by omega)]
theorem same_number {n a b : Nat} (short : n < 72057594037927936) (ha : 6 * n + 1 < a) (hb : 6 * n + 1 < b) {rest : Text} (le : rest.length ≤ n)
    (d : BitVec 64) (neg : Bool) : number a rest d neg = number b rest d neg := by
  unfold number
  rw [same_lead (a := a) (b := b) (by omega) (by omega) (by omega)]
  obtain ⟨w, t, e, tl, h⟩ := ran_lead (s := rest) (budget := b) (by omega) (by omega)
  rw [h]
  show fraction a rest d neg (w, t, e) = fraction b rest d neg (w, t, e)
  have l : ((t.take (Int.toNat (t.length : Int))).drop (Int.toNat 1)).length ≤ n := by simp only [List.length_drop, List.length_take]; omega
  unfold fraction
  simp only []
  rw [same_fraction (a := a) (b := b) (by omega) (by omega) (by omega)]
theorem same_step (s : Text) {n a b : Nat} (short : n < 72057594037927936) (ha : 6 * n + 1 < a) (hb : 6 * n + 1 < b) (inside : Bool) {rest : Text} (le : rest.length ≤ n)
    (d : BitVec 64) (i : Int) (neg : Bool) (v f z : BitVec 64) : step s a inside rest d i neg v f z = step s b inside rest d i neg v f z := by
  rw [step_eq, step_eq, same_finish short ha hb le, same_number short ha hb le]

theorem loop (s : Text) {n : Nat} (short : n < 72057594037927936) (left : Nat) (inside : Bool) (rest : Text) (d : BitVec 64) (i : Int) (neg : Bool) (v f z : BitVec 64)
    (h : Inv n inside rest i f z left) :
    ∃ d' e, Known d' e ∧ ∀ budget fuel, 6 * n + 1 < budget → left < fuel → run s budget fuel inside rest d i neg v f z = .done d' e := by
  induction left using Nat.strongRecOn generalizing inside rest d i neg v f z with
  | ind left ih =>
    rcases visit s short (budget := 6 * n + 2) (by omega) inside rest d i neg v f z left h with ⟨r, e, h', z⟩ | ⟨_, _, _, _, _, _, _, _, l, less, inv, h'⟩
    · refine ⟨r, e, z, fun budget fuel hb hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      rw [run, same_step s short hb (b := 6 * n + 2) (by omega) inside h.1, h']
    · obtain ⟨r, e, z, go⟩ := ih l less _ _ _ _ _ _ _ _ inv
      refine ⟨r, e, z, fun budget fuel hb hf => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      rw [run, same_step s short hb (b := 6 * n + 2) (by omega) inside h.1, h']
      exact go budget k hb (by omega)

theorem start (s : Text) (budget : Nat) :
    (∃ d e, entry s budget = .done d e ∧ Known d e) ∨
    ∃ rest neg, rest.length ≤ s.length ∧ entry s budget = .next false rest 0 0 neg 0 0 0 := by
  have cut : ((s.take (Int.toNat (s.length : Int))).drop (Int.toNat 1)).length ≤ s.length := by
    simp only [List.length_drop, List.length_take]; omega
  unfold entry
  by_cases ne : s ≠ []
  · have : 0 < s.length := List.length_pos_iff.2 ne
    rw [if_pos ne, if_pos (by omega)]
    simp only [if_pos (show 0 ≤ 1 ∧ 1 ≤ (s.length : Int) ∧ (s.length : Int) ≤ s.length by omega)]
    repeat' split
    all_goals first
      | exact .inl ⟨_, false, rfl, known_zero⟩
      | exact .inl ⟨_, true, rfl, known_error⟩
      | exact .inr ⟨_, _, cut, rfl⟩
      | exact .inr ⟨_, _, Nat.le_refl _, rfl⟩
  · rw [if_neg ne]
    repeat' split
    all_goals first
      | exact .inl ⟨_, false, rfl, known_zero⟩
      | exact .inl ⟨_, true, rfl, known_error⟩
      | exact .inr ⟨_, _, Nat.le_refl _, rfl⟩

theorem ends (s : Text) (short : s.length < 72057594037927936) :
    ∃ r : Result, ∀ fuel, 6 * s.length + 3 ≤ fuel → NS.implementation s fuel = .done (duration r) (failed r) := by
  unfold NS.implementation
  have same (budget : Nat) : entry s budget = entry s 0 := rfl
  rcases start s 0 with ⟨d, e, h, z⟩ | ⟨rest, neg, le, h⟩
  · refine ⟨⟨d, e, z⟩, fun fuel _ => ?_⟩
    rw [same, h, duration_mk, failed_mk]
  · obtain ⟨d, e, z, go⟩ := loop s short (3 * rest.length + 2) false rest 0 0 neg 0 0 0 ⟨le, by rw [if_neg (by decide)]⟩
    refine ⟨⟨d, e, z⟩, fun fuel _ => ?_⟩
    rw [same, h, duration_mk, failed_mk]
    exact go fuel fuel (by omega) (by omega)
end Parse

/-- What time.ParseDuration returns for a text. -/
noncomputable def parsed (s : Text) : Result :=
  open Classical in if h : s.length < 72057594037927936 then (Parse.ends s h).choose else ⟨0, true, known_error⟩
/-- time.ParseDuration ends without a panic. -/
theorem _root_.NS.written (s : Text) (short : s.length < 72057594037927936) (fuel : Nat) (enough : 6 * s.length + 3 ≤ fuel) :
    NS.implementation s fuel = .done (duration (parsed s)) (failed (parsed s)) := by
  unfold parsed
  rw [dif_pos short]
  exact (Parse.ends s short).choose_spec fuel enough
