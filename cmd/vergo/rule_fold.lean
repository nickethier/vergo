import RuleArithmetic

/- What strings.EqualFold returns when its second argument is an ASCII constant.

   Go compares such texts letter by letter. If it finds a byte outside ASCII, it
   goes on with whole characters and looks for other forms of each letter in the
   Unicode tables. Only two characters outside ASCII are a form of an ASCII
   letter: ſ (U+017F) of s and the Kelvin sign (U+212A) of k. So the result is
   `folds`, which needs no tables. This is proved here once, for every loop that
   makes the same passes. The rule prover shows that the loop in a rule's model
   does. -/
namespace RuleFold
open Lean Meta Elab Tactic RuleArithmetic

abbrev Text := List (BitVec 8)

/-! ### How the model reads characters. It has its own copies of these. -/

def decode (xs : List (BitVec 8)) : Nat × Nat :=
  let a := xs[0]?.map BitVec.toNat |>.getD 0
  let b := xs[1]?.map BitVec.toNat |>.getD 0
  let c := xs[2]?.map BitVec.toNat |>.getD 0
  let d := xs[3]?.map BitVec.toNat |>.getD 0
  let cont := fun v : Nat => 128 ≤ v ∧ v < 192
  if xs.isEmpty then (65533, 0)
  else if a < 128 then (a, 1)
  else if 194 ≤ a ∧ a < 224 ∧ cont b then ((a % 32) * 64 + b % 64, 2)
  else if 224 ≤ a ∧ a < 240 ∧ cont b ∧ cont c ∧
      (a ≠ 224 ∨ b ≥ 160) ∧ (a ≠ 237 ∨ b < 160) then
    ((a % 16) * 4096 + (b % 64) * 64 + c % 64, 3)
  else if 240 ≤ a ∧ a ≤ 244 ∧ cont b ∧ cont c ∧ cont d ∧
      (a ≠ 240 ∨ b ≥ 144) ∧ (a ≠ 244 ∨ b < 144) then
    ((a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64, 4)
  else (65533, 1)

def runeAt (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then 65533 else (decode (xs.drop i.toNat)).1

def nextOffset (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then i else i + (decode (xs.drop i.toNat)).2

/-! ### The result -/

/-- Whether two bytes are the same letter, or equal. -/
def same (a c : BitVec 8) : Bool :=
  a == c || (65 ≤ c.toNat && c.toNat ≤ 90 && a.toNat == c.toNat + 32) || (97 ≤ c.toNat && c.toNat ≤ 122 && a.toNat + 32 == c.toNat)

/-- `folds t s` is what `strings.EqualFold(s, t)` returns for an ASCII `t`. -/
def folds : Text → Text → Bool
  | [], s => s.isEmpty
  | c :: t, s =>
    match s with
    | [] => false
    | a :: s =>
      if same a c then folds t s
      else match s with
        | [] => false
        | b :: s =>
          if (c = 83 ∨ c = 115) ∧ a = 197 ∧ b = 191 then folds t s
          else match s with
            | [] => false
            | d :: s => if (c = 75 ∨ c = 107) ∧ a = 226 ∧ b = 132 ∧ d = 170 then folds t s else false

def lower (c : BitVec 8) : BitVec 8 := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then BitVec.ofNat 8 (c.toNat + 32) else c

/-- The next form of an ASCII letter, as unicode.SimpleFold gives it. -/
def turn (c : Nat) : Int :=
  if c = 107 then 8490 else if c = 115 then 383
  else if 65 ≤ c ∧ c ≤ 90 then c + 32 else if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

/-! ### The loops of Go's EqualFold

The generated model has one state for its three loops: over the bytes, over the
characters, and over the forms of one character. -/

abbrev State := Bool × Bool × Int × Text × Int × Int × Text × Int × Int

def bytes (n i : Int) : State := (false, false, i, [], 0, n, [], 0, 0)
def chars (s : Text) (i : Int) (t : Text) : State := (false, true, i, t, 0, 0, s, 0, 0)
def forms (s : Text) (i : Int) (t : Text) (r low high : Int) : State := (true, false, i, t, r, 0, s, low, high)

/-- What `run`, with the fuel `b` for the calls in a pass, does in one pass. -/
structure Passes {Step : Type} (run : Nat → Nat → State → Step) (done : Bool → Step) (s t : Text) : Prop where
  bytes_end : ∀ b f (i : Nat), (i : Int) = min (s.length : Int) t.length →
    run b (f + 1) (bytes (min (s.length : Int) t.length) i) = done (decide ((s.length : Int) = t.length))
  bytes_same : ∀ b f (i : Nat) x c, i < 1073741824 → s[i]? = some x → t[i]? = some c → x.toNat < 128 → c.toNat < 128 → same x c = true →
    run b (f + 1) (bytes (min (s.length : Int) t.length) i) = run b f (bytes (min (s.length : Int) t.length) ((i + 1 : Nat) : Int))
  bytes_other : ∀ b f (i : Nat) x c, i < 1073741824 → s[i]? = some x → t[i]? = some c → x.toNat < 128 → c.toNat < 128 → same x c = false →
    run b (f + 1) (bytes (min (s.length : Int) t.length) i) = done false
  bytes_chars : ∀ b f (i : Nat) x c, i < 1073741824 → s[i]? = some x → t[i]? = some c → 128 ≤ x.toNat → c.toNat < 128 →
    run b (f + 1) (bytes (min (s.length : Int) t.length) i) = run b f (chars (s.drop i) 0 (t.drop i))
  chars_end : ∀ b f u i t, ¬ i < (u.length : Int) → run b (f + 1) (chars u i t) = done (decide ((t.length : Int) = 0))
  chars_long : ∀ b f u i, i < (u.length : Int) → run b (f + 1) (chars u i []) = done false
  chars_same : ∀ b f u i (x : Nat) c t, i < (u.length : Int) → runeAt u i = x → x < 128 → c.toNat < 128 → same (BitVec.ofNat 8 x) c = true →
    run b (f + 1) (chars u i (c :: t)) = run b f (chars u (nextOffset u i) t)
  chars_other : ∀ b f u i (x : Nat) c t, i < (u.length : Int) → runeAt u i = x → x < 128 → c.toNat < 128 → same (BitVec.ofNat 8 x) c = false →
    run b (f + 1) (chars u i (c :: t)) = done false
  chars_forms : ∀ b f u i c t, i < (u.length : Int) → 128 ≤ runeAt u i → c.toNat < 128 →
    run b (f + 1) (chars u i (c :: t)) = run b f (forms u (nextOffset u i) t (turn c.toNat) c.toNat (runeAt u i))
  forms_ascii : ∀ b f u i t (r : Nat) (low high : Int), r < 128 → (r : Int) ≠ low → r < high →
    run b (f + 1) (forms u i t r low high) = run b f (forms u i t (turn r) low high)
  forms_s : ∀ b f u i t (low high : Int), 383 ≠ low → 383 < high →
    run (b + 16) (f + 1) (forms u i t 383 low high) = run (b + 16) f (forms u i t 83 low high)
  forms_k : ∀ b f u i t (low high : Int), 8490 ≠ low → 8490 < high →
    run (b + 16) (f + 1) (forms u i t 8490 low high) = run (b + 16) f (forms u i t 75 low high)
  forms_found : ∀ b f u i t (low high : Int), run b (f + 1) (forms u i t high low high) = run b f (chars u i t)
  forms_none : ∀ b f u i t (r low high : Int), (r = low ∨ ¬ r < high) → r ≠ high → run b (f + 1) (forms u i t r low high) = done false

theorem decode_ascii (a : BitVec 8) (s : Text) (h : a.toNat < 128) : decode (a :: s) = (a.toNat, 1) := by
  simp [decode, h]

theorem decode_other (a : BitVec 8) (s : Text) (h : 128 ≤ a.toNat) : 128 ≤ (decode (a :: s)).1 := by
  simp only [decode, List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first | omega | (simp only []; omega)

theorem byte (a : BitVec 8) (n : Nat) (h : a.toNat = n) : a = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_ofNat]; omega

/-- The bytes of the two characters outside ASCII. -/
theorem decode_special (s : Text) : ((decode s).1 = 383 → ∃ r, s = 197 :: 191 :: r ∧ (decode s).2 = 2) ∧
    ((decode s).1 = 8490 → ∃ r, s = 226 :: 132 :: 170 :: r ∧ (decode s).2 = 3) := by
  have second (a b : Nat) (h : 194 ≤ a ∧ a < 224 ∧ 128 ≤ b ∧ b < 192) :
      (a % 32 * 64 + b % 64 = 383 → a = 197 ∧ b = 191) ∧ a % 32 * 64 + b % 64 ≠ 8490 := by omega
  have third (a b c : Nat) (h : 224 ≤ a ∧ a < 240 ∧ (128 ≤ b ∧ b < 192) ∧ (128 ≤ c ∧ c < 192) ∧ (a ≠ 224 ∨ b ≥ 160)) :
      a % 16 * 4096 + b % 64 * 64 + c % 64 ≠ 383 ∧
      (a % 16 * 4096 + b % 64 * 64 + c % 64 = 8490 → a = 226 ∧ b = 132 ∧ c = 170) := by omega
  have fourth (a b c d : Nat) (h : 240 ≤ a ∧ a ≤ 244 ∧ 128 ≤ b ∧ b < 192 ∧ (a ≠ 240 ∨ b ≥ 144)) :
      65536 ≤ a % 8 * 262144 + b % 64 * 4096 + c % 64 * 64 + d % 64 := by omega
  have get (x : Option (BitVec 8)) (n : Nat) (h : (x.map BitVec.toNat).getD 0 = n + 1) : x = some (BitVec.ofNat 8 (n + 1)) := by
    cases x with
    | none => simp at h
    | some x => rw [byte x (n + 1) (by simpa using h)]
  simp only [decode]
  split
  · simp
  split
  · simp only []; constructor <;> intro <;> omega
  split
  · rename_i h
    have := second _ _ ⟨h.1, h.2.1, h.2.2⟩
    refine ⟨fun e => ?_, fun e => absurd e this.2⟩
    have ⟨ha, hb⟩ := this.1 e
    match s, get _ 196 ha, get _ 190 hb with
    | a :: b :: r, ha, hb => simp at ha hb; subst ha hb; exact ⟨r, rfl, rfl⟩
  split
  · rename_i h
    have := third _ _ _ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    refine ⟨fun e => absurd e this.1, fun e => ?_⟩
    have ⟨ha, hb, hc⟩ := this.2 e
    match s, get _ 225 ha, get _ 131 hb, get _ 169 hc with
    | a :: b :: c :: r, ha, hb, hc => simp at ha hb hc; subst ha hb hc; exact ⟨r, rfl, rfl⟩
  split
  · rename_i h
    have := fourth _ _ ((s[2]?.map BitVec.toNat).getD 0) ((s[3]?.map BitVec.toNat).getD 0) ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.2.1⟩
    constructor <;> intro e <;> simp only [] at e <;> omega
  · simp

theorem decode_bytes (r : Text) : decode (197 :: 191 :: r) = (383, 2) ∧ decode (226 :: 132 :: 170 :: r) = (8490, 3) := by
  constructor <;> simp [decode]

theorem same_ascii (a c : BitVec 8) (hc : c.toNat < 128) (h : same a c = true) : a.toNat < 128 := by
  simp only [same, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | h) | h <;> omega

theorem folds_same (a c : BitVec 8) (s t : Text) (h : same a c = true) : folds (c :: t) (a :: s) = folds t s := by
  rw [folds.eq_def]; simp only [h, ↓reduceIte]
theorem folds_s (c : BitVec 8) (r t : Text) (h : c = 83 ∨ c = 115) : folds (c :: t) (197 :: 191 :: r) = folds t r := by
  rcases h with rfl | rfl <;> rfl
theorem folds_k (c : BitVec 8) (r t : Text) (h : c = 75 ∨ c = 107) : folds (c :: t) (226 :: 132 :: 170 :: r) = folds t r := by
  rcases h with rfl | rfl <;> rfl

/-- With the fuel `n` or more, `run` returns `x`. -/
def Gives {Step : Type} (run : Nat → Nat → State → Step) (s : State) (n : Nat) (x : Step) : Prop :=
  ∀ b f, n ≤ f → run (b + 16) f s = x

theorem Gives.step {Step : Type} {run : Nat → Nat → State → Step} {s s' : State} {n : Nat} {x : Step} (h : Gives run s' n x)
    (one : ∀ b f, run (b + 16) (f + 1) s = run (b + 16) f s') : Gives run s (n + 1) x := by
  intro b f hf
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [one]; exact h b f (by omega)

theorem Gives.last {Step : Type} {run : Nat → Nat → State → Step} {s : State} {x : Step}
    (one : ∀ b f, run (b + 16) (f + 1) s = x) (n : Nat := 0) : Gives run s (n + 1) x := by
  intro b f hf
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact one b f

theorem Gives.more {Step : Type} {run : Nat → Nat → State → Step} {s : State} {n m : Nat} {x : Step} (h : Gives run s n x)
    (le : n ≤ m) : Gives run s m x := fun b f hf => h b f (by omega)

section
variable {Step : Type} {run : Nat → Nat → State → Step} {done : Bool → Step} {s₀ t₀ : Text} (P : Passes run done s₀ t₀)
include P

/-- The loop over the forms of an ASCII letter finds only the two characters. -/
theorem forms_run (u : Text) (i : Int) (t : Text) (c : Nat) (hc : c < 128) (x : Int) (hx : 128 ≤ x) (n : Nat) (y : Bool)
    (rest : ((c = 83 ∨ c = 115) ∧ x = 383 ∨ (c = 75 ∨ c = 107) ∧ x = 8490) → Gives run (chars u i t) n (done y))
    (none : ¬ ((c = 83 ∨ c = 115) ∧ x = 383 ∨ (c = 75 ∨ c = 107) ∧ x = 8490) → y = false) :
    Gives run (forms u i t (turn c) c x) (n + 4) (done y) := by
  have found (low : Int) (h : (c = 83 ∨ c = 115) ∧ x = 383 ∨ (c = 75 ∨ c = 107) ∧ x = 8490) :
      Gives run (forms u i t x low x) (n + 1) (done y) :=
    (rest h).step fun b f => P.forms_found (b + 16) f u i t low x
  have missed (r low : Int) (h : r = low ∨ ¬ r < x) (h' : r ≠ x)
      (no : ¬ ((c = 83 ∨ c = 115) ∧ x = 383 ∨ (c = 75 ∨ c = 107) ∧ x = 8490)) :
      Gives run (forms u i t r low x) 1 (done y) := by
    rw [none no]; exact .last fun b f => P.forms_none (b + 16) f u i t r low x h h'
  have ascii (r : Nat) (low : Int) {m : Nat} {z : Step} (h : r < 128) (h1 : (r : Int) ≠ low) (h2 : (r : Int) < x)
      (g : Gives run (forms u i t (turn r) low x) m z) : Gives run (forms u i t r low x) (m + 1) z :=
    g.step fun b f => P.forms_ascii (b + 16) f u i t r low x h h1 h2
  by_cases h1 : c = 83
  · subst h1
    refine (ascii 115 83 (by omega) (by omega) (by omega) (m := n + 2) ?_).more (by omega)
    show Gives run (forms u i t 383 83 x) _ _
    by_cases e : x = 383
    · subst e; exact (found _ (by omega)).more (by omega)
    · by_cases l : 383 < x
      · refine Gives.more (n := 2) (Gives.step (s' := forms u i t 83 83 x) ?_ fun b f => P.forms_s b f u i t 83 x (by omega) l) (by omega)
        exact missed _ _ (.inl rfl) (by omega) (by omega)
      · exact (missed _ _ (.inr l) (by omega) (by omega)).more (by omega)
  by_cases h2 : c = 75
  · subst h2
    refine (ascii 107 75 (by omega) (by omega) (by omega) (m := n + 2) ?_).more (by omega)
    show Gives run (forms u i t 8490 75 x) _ _
    by_cases e : x = 8490
    · subst e; exact (found _ (by omega)).more (by omega)
    · by_cases l : 8490 < x
      · refine Gives.more (n := 2) (Gives.step (s' := forms u i t 75 75 x) ?_ fun b f => P.forms_k b f u i t 75 x (by omega) l) (by omega)
        exact missed _ _ (.inl rfl) (by omega) (by omega)
      · exact (missed _ _ (.inr l) (by omega) (by omega)).more (by omega)
  by_cases h3 : c = 115
  · subst h3
    show Gives run (forms u i t 383 115 x) _ _
    by_cases e : x = 383
    · subst e; exact (found _ (by omega)).more (by omega)
    · by_cases l : 383 < x
      · refine Gives.more (n := 3) (Gives.step (s' := forms u i t (83 : Nat) 115 x) ?_ fun b f => P.forms_s b f u i t 115 x (by omega) l) (by omega)
        exact ascii 83 115 (by omega) (by omega) (by omega) (missed _ _ (.inl rfl) (show (115 : Int) ≠ x by omega) (by omega))
      · exact (missed _ _ (.inr l) (by omega) (by omega)).more (by omega)
  by_cases h4 : c = 107
  · subst h4
    show Gives run (forms u i t 8490 107 x) _ _
    by_cases e : x = 8490
    · subst e; exact (found _ (by omega)).more (by omega)
    · by_cases l : 8490 < x
      · refine Gives.more (n := 3) (Gives.step (s' := forms u i t (75 : Nat) 107 x) ?_ fun b f => P.forms_k b f u i t 107 x (by omega) l) (by omega)
        exact ascii 75 107 (by omega) (by omega) (by omega) (missed _ _ (.inl rfl) (show (107 : Int) ≠ x by omega) (by omega))
      · exact (missed _ _ (.inr l) (by omega) (by omega)).more (by omega)
  -- The other letters have two forms, and other characters have one.
  by_cases up : 65 ≤ c ∧ c ≤ 90
  · have e : turn c = ((c + 32 : Nat) : Int) := by simp only [turn]; repeat' split <;> omega
    have e' : turn (c + 32) = c := by simp only [turn]; repeat' split <;> omega
    rw [e]
    refine Gives.more (n := 2) (ascii (c + 32) c (by omega) (by omega) (by omega) ?_) (by omega)
    rw [e']
    exact missed _ _ (.inl rfl) (by omega) (by omega)
  by_cases low : 97 ≤ c ∧ c ≤ 122
  · have e : turn c = ((c - 32 : Nat) : Int) := by simp only [turn]; repeat' split <;> omega
    have e' : turn (c - 32) = c := by simp only [turn]; repeat' split <;> omega
    rw [e]
    refine Gives.more (n := 2) (ascii (c - 32) c (by omega) (by omega) (by omega) ?_) (by omega)
    rw [e']
    exact missed _ _ (.inl rfl) (by omega) (by omega)
  have e : turn c = c := by simp only [turn]; repeat' split <;> omega
  rw [e]
  exact (missed _ _ (.inl rfl) (by omega) (by omega)).more (by omega)

/-- The loop over the characters. -/
theorem chars_run (u t : Text) (i : Nat) (ascii : ∀ c ∈ t, c.toNat < 128) :
    Gives run (chars u i t) (6 * t.length + 1) (done (folds t (u.drop i))) := by
  induction t generalizing i with
  | nil =>
    by_cases h : i < u.length
    · refine .last (n := 0) fun b f => ?_
      rw [P.chars_long _ _ _ _ (by omega)]
      congr 1
      simp [folds]; omega
    · refine .last (n := 0) fun b f => ?_
      rw [P.chars_end _ _ _ _ _ (by omega)]
      congr 1
      simp [folds]; omega
  | cons c t ih =>
    have hc := ascii c (by simp)
    have ih := fun i => ih i fun c h => ascii c (by simp [h])
    by_cases h : i < u.length
    · have next : nextOffset u i = ((i + (decode (u.drop i)).2 : Nat) : Int) := by
        simp only [nextOffset, Int.toNat_natCast]; split <;> omega
      have rune : runeAt u i = (decode (u.drop i)).1 := by
        simp only [runeAt, Int.toNat_natCast]; split <;> omega
      have cut : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons ..
      have after (k : Nat) : u.drop (i + k) = (u.drop i).drop k := by rw [List.drop_drop]
      generalize u[i] = a at cut
      by_cases ha : a.toNat < 128
      · have d := decode_ascii a (u.drop (i + 1)) ha
        rw [← cut] at d
        rw [d] at next rune
        have back : BitVec.ofNat 8 a.toNat = a := by simp
        cases e : same a c with
        | true =>
          have := (ih (i + 1)).step fun b f => by
            have := P.chars_same (b + 16) f u i a.toNat c t (by omega) rune ha hc (by rw [back]; exact e)
            rw [next] at this; exact this
          refine Gives.more ?_ (show 6 * t.length + 1 + 1 ≤ _ by simp only [List.length_cons]; omega)
          rw [cut, folds_same _ _ _ _ e]; exact this
        | false =>
          refine .last (n := 6 * (c :: t).length) fun b f => ?_
          rw [P.chars_other (b + 16) f u i a.toNat c t (by omega) rune ha hc (by rw [back]; exact e), cut]
          simp only [folds, e, Bool.false_eq_true, ↓reduceIte]
          congr 1
          repeat' split
          all_goals first | rfl | (rename_i h; have := congrArg BitVec.toNat h.2.1; simp at this; omega)
                          | (rename_i h; have := congrArg BitVec.toNat h.2; simp at this; omega)
      · have big := decode_other a (u.drop (i + 1)) (by omega)
        rw [← cut] at big
        have no : same a c = false := by
          cases e : same a c with
          | false => rfl
          | true => exact absurd (same_ascii a c hc e) ha
        refine Gives.more (Gives.step (forms_run P u (nextOffset u i) t c.toNat hc (runeAt u i) (by omega) (6 * t.length + 1)
          (folds (c :: t) (u.drop i)) ?_ ?_) fun b f => P.chars_forms (b + 16) f u i c t (by omega) (by omega) hc)
          (by simp only [List.length_cons]; omega)
        · rw [rune, next]
          intro h
          have again := ih (i + (decode (u.drop i)).2)
          rw [after] at again
          rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
          · obtain ⟨r, e, two⟩ := (decode_special (u.drop i)).1 (by omega)
            have hc : c = 83 ∨ c = 115 := hc.imp (byte c 83) (byte c 115)
            rw [two, e] at again
            rw [two, e]
            rw [folds_s _ _ _ hc]
            exact again
          · obtain ⟨r, e, two⟩ := (decode_special (u.drop i)).2 (by omega)
            have hc : c = 75 ∨ c = 107 := hc.imp (byte c 75) (byte c 107)
            rw [two, e] at again
            rw [two, e]
            rw [folds_k _ _ _ hc]
            exact again
        · rw [rune]
          intro h
          rw [cut]
          simp only [folds, no, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i b s e
            split
            · rename_i k
              rw [cut, e, k.2.1, k.2.2, (decode_bytes s).1] at h
              rcases k.1 with rfl | rfl <;> simp at h
            · split
              · rfl
              · rename_i d s
                split
                · rename_i k
                  rw [cut, e, k.2.1, k.2.2.1, k.2.2.2, (decode_bytes s).2] at h
                  rcases k.1 with rfl | rfl <;> simp at h
                · rfl
    · refine .last (n := 6 * (c :: t).length) fun b f => ?_
      rw [P.chars_end _ _ _ _ _ (by omega), List.drop_eq_nil_of_le (by omega)]
      rfl

/-- The loop over the bytes. -/
theorem bytes_run (short : t₀.length < 1073741824) (ascii : ∀ c ∈ t₀, c.toNat < 128) (k i : Nat) (hk : i + k = t₀.length) (hi : i ≤ s₀.length)
    (y : Bool) (hy : folds (t₀.drop i) (s₀.drop i) = y) :
    Gives run (bytes (min (s₀.length : Int) t₀.length) i) (7 * k + 2) (done y) := by
  induction k generalizing i with
  | zero =>
    refine Gives.more (n := 1) (.last (n := 0) fun b f => ?_) (by omega)
    rw [P.bytes_end _ _ _ (by omega), ← hy, List.drop_eq_nil_of_le (show t₀.length ≤ i by omega)]
    congr 1
    rw [Bool.eq_iff_iff, folds, List.isEmpty_iff, decide_eq_true_eq, List.drop_eq_nil_iff]; omega
  | succ k ih =>
    by_cases h : i < s₀.length
    · have cs : s₀.drop i = s₀[i] :: s₀.drop (i + 1) := List.drop_eq_getElem_cons ..
      have ct : t₀.drop i = t₀[i] :: t₀.drop (i + 1) := List.drop_eq_getElem_cons ..
      have hc : (t₀[i]).toNat < 128 := ascii _ (List.getElem_mem ..)
      have gs : s₀[i]? = some s₀[i] := List.getElem?_eq_getElem ..
      have gt : t₀[i]? = some t₀[i] := List.getElem?_eq_getElem ..
      by_cases ha : (s₀[i]).toNat < 128
      · cases e : same s₀[i] t₀[i] with
        | true =>
          refine Gives.more (Gives.step (ih (i + 1) (by omega) (by omega) ?_)
            fun b f => P.bytes_same (b + 16) f i _ _ (by omega) gs gt ha hc e) (by omega)
          rw [cs, ct, folds_same _ _ _ _ e] at hy; exact hy
        | false =>
          refine Gives.more (n := 1) (.last (n := 0) fun b f => ?_) (by omega)
          rw [P.bytes_other (b + 16) f i _ _ (by omega) gs gt ha hc e, ← hy, cs, ct]
          simp only [folds, e, Bool.false_eq_true, ↓reduceIte]
          congr 1
          repeat' split
          all_goals first | rfl | (rename_i h; have := congrArg BitVec.toNat h.2.1; simp at this; omega)
                          | (rename_i h; have := congrArg BitVec.toNat h.2; simp at this; omega)
      · refine Gives.more (Gives.step (s' := chars (s₀.drop i) 0 (t₀.drop i)) (n := 6 * (k + 1) + 1) ?_
          fun b f => P.bytes_chars (b + 16) f i _ _ (by omega) gs gt (by omega) hc) (by omega)
        have := chars_run P (s₀.drop i) (t₀.drop i) 0 fun c h => ascii c (List.mem_of_mem_drop h)
        rw [List.drop_zero, hy, List.length_drop, show t₀.length - i = k + 1 by omega] at this
        exact this
    · refine Gives.more (n := 1) (.last (n := 0) fun b f => ?_) (by omega)
      rw [P.bytes_end _ _ _ (by omega), ← hy, List.drop_eq_nil_of_le (show s₀.length ≤ i by omega),
        show t₀.drop i = t₀[i] :: t₀.drop (i + 1) from List.drop_eq_getElem_cons ..]
      congr 1
      simp [folds]; omega

theorem fold_run (short : t₀.length < 1073741824) (ascii : ∀ c ∈ t₀, c.toNat < 128) :
    ∃ n, ∀ f, n ≤ f → run f f (bytes (min (s₀.length : Int) t₀.length) 0) = done (folds t₀ s₀) := by
  refine ⟨7 * t₀.length + 18, fun f hf => ?_⟩
  have := bytes_run P short ascii t₀.length 0 (by omega) (by omega) _ rfl (f - 16) f (by omega)
  rw [show f - 16 + 16 = f by omega] at this
  exact this
end

/-! ### Showing that a generated model makes these passes -/

theorem same_iff (a c : BitVec 8) : same a c = true ↔ a.toNat = c.toNat ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90 ∧ a.toNat = c.toNat + 32) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122 ∧ a.toNat + 32 = c.toNat) := by
  simp [same, BitVec.toNat_eq, or_assoc, and_assoc]
theorem same_not (a c : BitVec 8) : same a c = false ↔ ¬ (a.toNat = c.toNat ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90 ∧ a.toNat = c.toNat + 32) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122 ∧ a.toNat + 32 = c.toNat)) := by
  rw [← same_iff, Bool.not_eq_true]

theorem word (c : BitVec 8) : (BitVec.ofNat 32 c.toNat).toInt = c.toNat := by
  have := c.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega
theorem plain (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem letter (x : Nat) (h : x < 128) : (BitVec.ofInt 32 ((BitVec.ofInt 32 (97 + (x : Int))).toInt - 65)).toInt = 32 + (x : Int) := by
  rw [plain (97 + (x : Int)) (by omega), plain _ (by omega)]; omega
theorem next_byte32 (i : Nat) (h : i < 1073741824) : (BitVec.ofInt 32 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem next_byte (i : Nat) (h : i < 1073741824) : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem high (a c : BitVec 8) : (a ||| c).toNat < 128 ↔ a.toNat < 128 ∧ c.toNat < 128 := by
  rw [BitVec.toNat_or]
  constructor
  · intro h; exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h; exact Nat.or_lt_two_pow (n := 7) h.1 h.2
theorem high' (a c : BitVec 8) : 128 ≤ (a ||| c).toNat ↔ 128 ≤ a.toNat ∨ 128 ≤ c.toNat := by
  have := high a c; omega

theorem of_ite {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (yes : c → p a) (no : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

/-- Split the goal at its first condition, and drop a case that cannot happen. -/
elab "follow_if" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal ← instantiateMVars (← g.getType)
    let some e := goal.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars | throwError "no condition"
    let #[α, c, dec, a, b] := e.getAppArgs | throwError "no condition"
    let motive ← withLocalDeclD `z α fun z => do mkLambdaFVars #[z] (goal.replace fun y => if y == e then some z else none)
    let at_ (x : Expr) : Expr := motive.beta #[x]
    let side (h x : Expr) : MetaM MVarId := do
      return (← mkFreshExprSyntheticOpaqueMVar (.forallE `h h (at_ x) .default)).mvarId!
    let (yes, no) := (← side c a, ← side (mkNot c) b)
    g.assign (mkAppN (mkConst ``of_ite) #[α, motive, c, dec, a, b, .mvar yes, .mvar no])
    let mut left := #[]
    for g in [yes, no] do
      let (_, g) ← g.intro1P
      setGoals [g]
      evalTactic (← `(tactic| try (exfalso; omega)))
      left := left ++ (← getGoals)
    setGoals left.toList

theorem cut_one (c : BitVec 8) (t : Text) : ((c :: t).take (Int.toNat ((c :: t).length : Int))).drop (Int.toNat 1) = t := by simp

/-- Follow the conditions of one pass and compare the outcomes. -/
macro "one_pass" : tactic => `(tactic| (
  (try simp only [cut_one])
  (try simp only [Int.toNat_natCast, List.take_length])
  (try simp only [BitVec.ofNat_eq_ofNat, ge_iff_le, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, high', BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, List.length_cons, Nat.reduceSub])
  (repeat' follow_if) <;> first
    | with_reducible rfl
    | (congr 1; simp only [decide_eq_decide]; omega)))

theorem lower_nat (c : BitVec 8) : (lower c).toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  simp only [lower]; split <;> simp only [BitVec.toNat_ofNat] <;> omega
theorem same_lower (a c : BitVec 8) : same a (lower c) = same a c := by
  rw [Bool.eq_iff_iff, same_iff, same_iff, lower_nat]; split <;> omega

/-- The case of the constant does not matter. -/
theorem folds_lower (t s : Text) : folds (t.map lower) s = folds t s := by
  induction t generalizing s with
  | nil => rfl
  | cons c t ih =>
    have n := lower_nat c
    have hs : (lower c = 83 ∨ lower c = 115) = (c = 83 ∨ c = 115) := by
      simp only [BitVec.toNat_eq, n, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      split <;> (apply propext; omega)
    have hk : (lower c = 75 ∨ lower c = 107) = (c = 75 ∨ c = 107) := by
      simp only [BitVec.toNat_eq, n, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
      split <;> (apply propext; omega)
    rw [List.map_cons, folds.eq_def, folds.eq_def (c :: t)]
    simp only [same_lower, ih, hs, hk]

theorem fold_result {Step : Type} {run : Nat → Nat → State → Step} {done : Bool → Step} {s t small : Text}
    (P : Passes run done s t) (short : t.length < 1073741824) (ascii : t.all (·.toNat < 128) = true) (h : t.map lower = small) :
    ∃ n, ∀ f, n ≤ f → run f f (bytes (min (s.length : Int) t.length) 0) = done (folds small s) := by
  subst h
  rw [folds_lower]
  exact fold_run P short fun c m => by simpa using List.all_eq_true.mp ascii c m

theorem folds_nil (s : Text) (h : folds [] s = true) : s = [] := by simpa [folds] using h

theorem folds_any (c : BitVec 8) (t s : Text) (h : folds (c :: t) s = true) :
    (∃ a r, s = a :: r ∧ same a c = true ∧ folds t r = true) ∨
    ((c = 83 ∨ c = 115) ∧ ∃ r, s = 197 :: 191 :: r ∧ folds t r = true) ∨
    ((c = 75 ∨ c = 107) ∧ ∃ r, s = 226 :: 132 :: 170 :: r ∧ folds t r = true) := by
  rw [folds.eq_def] at h
  simp only [] at h
  split at h
  · simp at h
  · rename_i a s
    split at h
    · rename_i e; exact .inl ⟨a, s, rfl, e, h⟩
    · split at h
      · simp at h
      · rename_i b s
        split at h
        · rename_i e; obtain ⟨hc, rfl, rfl⟩ := e; exact .inr (.inl ⟨hc, s, rfl, h⟩)
        · split at h
          · simp at h
          · rename_i d s
            split at h
            · rename_i e; obtain ⟨hc, rfl, rfl, rfl⟩ := e; exact .inr (.inr ⟨hc, s, rfl, h⟩)
            · simp at h

/-- The two forms of a letter are `c` and `u`, or it has only one. -/
def forms? (c u : BitVec 8) : Bool :=
  if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then u.toNat + 32 == c.toNat else u == c && !(65 ≤ c.toNat && c.toNat ≤ 90)

theorem same_forms (a c u : BitVec 8) (k : forms? c u = true) (h : same a c = true) : a = c ∨ a = u := by
  rw [same_iff] at h
  simp only [forms?] at k
  simp only [BitVec.toNat_eq]
  split at k <;> simp only [beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.toNat_eq] at k <;> omega

theorem folds_cases (c u : BitVec 8) (t s : Text) (k : (forms? c u && c != 115 && c != 107 && c != 83 && c != 75) = true) (h : folds (c :: t) s = true) :
    ∃ a r, s = a :: r ∧ (a = c ∨ a = u) ∧ folds t r = true := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at k
  rcases folds_any c t s h with ⟨a, r, e, m, f⟩ | ⟨n, _⟩ | ⟨n, _⟩
  · exact ⟨a, r, e, same_forms a c u k.1.1.1.1 m, f⟩
  · exact absurd n (fun n => n.elim k.1.2 k.1.1.1.2)
  · exact absurd n (fun n => n.elim k.2 k.1.1.2)
theorem folds_s_cases (t s : Text) (h : folds (115 :: t) s = true) :
    (∃ a r, s = a :: r ∧ (a = 115 ∨ a = 83) ∧ folds t r = true) ∨ ∃ r, s = 197 :: 191 :: r ∧ folds t r = true := by
  rcases folds_any 115 t s h with ⟨a, r, e, m, f⟩ | ⟨_, r⟩ | ⟨n, _⟩
  · exact .inl ⟨a, r, e, same_forms a 115 83 rfl m, f⟩
  · exact .inr r
  · exact absurd n (by decide)
theorem folds_k_cases (t s : Text) (h : folds (107 :: t) s = true) :
    (∃ a r, s = a :: r ∧ (a = 107 ∨ a = 75) ∧ folds t r = true) ∨ ∃ r, s = 226 :: 132 :: 170 :: r ∧ folds t r = true := by
  rcases folds_any 107 t s h with ⟨a, r, e, m, f⟩ | ⟨n, _⟩ | ⟨_, r⟩
  · exact .inl ⟨a, r, e, same_forms a 107 75 rfl m, f⟩
  · exact absurd n (by decide)
  · exact .inr r

/-! ### Finding the loops in a generated model -/

def isLoop (n : Name) : MetaM Bool := return (← getEnv).contains (n.getPrefix ++ `run)

def lastPart (n : Name) : String := match n with | .str _ s => s | _ => ""

def proof (goal : Term) (t : TacticM Syntax) : TacticM (Expr × Expr) := do
  let goal ← instantiateMVars (← Term.withSynthesize <| Term.elabTermEnsuringType goal (mkSort 0))
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
  unless rest.isEmpty do throwError "open goals for {goal}"
  return (goal, ← instantiateMVars m)

def proveBy (goal : Term) (t : TacticM Syntax) : TacticM Term := do
  let (goal, proof) ← proof goal t
  Term.exprToSyntax (← mkExpectedTypeHint proof goal)

/-- Prove `Passes` for the generated `run` of a loop, for all strings. The other
definitions that it needs are found by their use in a pass. A rule can come to
the same loop in several ways, so this keeps the proof as a theorem. -/
def provePasses (run ctors : Name) : TacticM Name := withLCtx {} {} do
  -- Lean allows only names inside that of the theorem that it checks.
  let name := (← Term.getDeclName?).getD .anonymous ++ run ++ `passes
  if (← getEnv).contains name then return name
  let ns := run.getPrefix
  let used (n : Name) : MetaM (Array Name) := return (← getConstInfoDefn n).value.getUsedConstants
  let inStep ← used (ns ++ `step)
  let calls := inStep.filter (lastPart · == "implementation")
  let #[fold] ← calls.filterM (isLoop ·) | throwError "not the loop of EqualFold"
  let #[decoder] ← calls.filterM fun n => return !(← isLoop n) | throwError "not the loop of EqualFold"
  let rans := inStep.filter fun n => (lastPart n).startsWith "ran"
  let entry := fold.getPrefix ++ `entry
  let #[table] := (← used entry).filter fun n => (lastPart n).startsWith "table" | throwError "not SimpleFold"
  let (runI, stepI, foldI, decoderI, entryI, tableI) :=
    (mkIdent run, mkIdent (ns ++ `step), mkIdent fold, mkIdent decoder, mkIdent entry, mkIdent table)
  let found ← match ← getConstInfo (fold.getPrefix ++ `run) with
    | i => forallTelescope i.type fun _ r => pure r.getAppFn.constName
  let (found, done) := (mkIdent (found ++ `done), mkIdent (ctors ++ `done))
  let small ← proveBy (← `(∀ r < 128, (BitVec.ofNat 32 ($tableI ((r : Nat) : Int)).toNat).toInt = turn r)) `(tactic| decide +kernel)
  let ascii ← proveBy (← `(∀ (r b : Nat), r < 128 → $foldI (r : Int) b = $found (turn r))) `(tactic| (
    intro r b h
    rw [← $small r h]
    simp only [$foldI:ident, $entryI:ident]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos]
    exact ⟨by omega, by simp only [List.length_cons, List.length_nil]; omega⟩))
  let long ← proveBy (← `(∀ b : Nat, $foldI 383 (b + 16) = $found 83)) `(tactic| (intro b; rfl))
  let kelvin ← proveBy (← `(∀ b : Nat, $foldI 8490 (b + 16) = $found 75)) `(tactic| (intro b; rfl))
  let first ← proveBy (← `(∀ (c : BitVec 8) (t : Text), c.toNat < 128 → $decoderI (c :: t) = .done ((c.toNat : Int), 1))) `(tactic| (
    intro c t h
    simp only [$decoderI:ident, List.getElem?_cons_zero, Option.getD_some, Int.toNat_zero, word c]
    rw [if_pos (by simp), if_pos (by simp), if_pos, if_pos (by simp)]
    simpa [BitVec.lt_def] using h))
  let runes ← proveBy (← `(∀ u i, $(mkIdent `Vergo.runeAt) u i = RuleFold.runeAt u i)) `(tactic| (intro _ _; rfl))
  let offsets ← proveBy (← `(∀ u i, $(mkIdent `Vergo.nextOffset) u i = RuleFold.nextOffset u i)) `(tactic| (intro _ _; rfl))
  let names := #[run, ns ++ `step, `Vergo.Run.bind, `Vergo.Outcome.bindOr] ++ rans
  let defs ← names.mapM fun n => `(Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let pass ← `(tactic| simp only [$defs,*, bytes, chars, forms, Bool.false_eq_true, ↓reduceIte] at ⊢)
  let _ := (runI, stepI)
  let (type, proof) ← proof (← `(∀ s t : Text, Passes (fun b f x => $runI s t b f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2) (fun r => $done r) s t)) `(tactic| (
    intro s t
    constructor
    case bytes_end => intro b f i h; $pass; rw [if_neg (by omega)]
    case bytes_same =>
      intro b f i x c small hs ht hx hc h
      have ⟨is, _⟩ := List.getElem?_eq_some_iff.mp hs
      have ⟨it, _⟩ := List.getElem?_eq_some_iff.mp ht
      rw [same_iff] at h
      $pass
      simp only [Int.toNat_natCast, hs, ht, Option.getD_some, next_byte i small, next_byte32 i small] <;> one_pass
    case bytes_other =>
      intro b f i x c small hs ht hx hc h
      have ⟨is, _⟩ := List.getElem?_eq_some_iff.mp hs
      have ⟨it, _⟩ := List.getElem?_eq_some_iff.mp ht
      rw [same_not] at h
      $pass
      simp only [Int.toNat_natCast, hs, ht, Option.getD_some] <;> one_pass
    case bytes_chars =>
      intro b f i x c small hs ht hx hc
      have ⟨is, _⟩ := List.getElem?_eq_some_iff.mp hs
      have ⟨it, _⟩ := List.getElem?_eq_some_iff.mp ht
      $pass
      simp only [Int.toNat_natCast, hs, ht, Option.getD_some] <;> one_pass
    case chars_end => intro b f u i t h; $pass; rw [if_neg h]
    case chars_long => intro b f u i h; $pass; rw [if_pos h, if_pos (by simp)]
    case chars_same =>
      intro b f u i x c t h rx hx hc e
      rw [same_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      $pass
      simp only [if_pos h, ($first c t hc), $runes:term, $offsets:term, rx, letter x hx, letter c.toNat hc] <;> one_pass
    case chars_other =>
      intro b f u i x c t h rx hx hc e
      rw [same_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      $pass
      simp only [if_pos h, ($first c t hc), $runes:term, $offsets:term, rx, letter x hx, letter c.toNat hc] <;> one_pass
    case chars_forms =>
      intro b f u i c t h big hc
      $pass
      simp only [if_pos h, ($first c t hc), $runes:term, $offsets:term, ($ascii c.toNat b hc)] <;> one_pass
    case forms_ascii =>
      intro b f u i t r low high h1 h2 h3
      $pass
      simp only [h2, h3, ne_eq, not_false_eq_true, ↓reduceIte, ($ascii r b h1)]
    case forms_s =>
      intro b f u i t low high h2 h3
      $pass
      simp only [h2, h3, ne_eq, not_false_eq_true, ↓reduceIte, $long:term]
    case forms_k =>
      intro b f u i t low high h2 h3
      $pass
      simp only [h2, h3, ne_eq, not_false_eq_true, ↓reduceIte, $kelvin:term]
    case forms_found =>
      intro b f u i t low high
      $pass
      simp only [Int.lt_irrefl, ↓reduceIte, ite_self]
    case forms_none =>
      intro b f u i t r low high h h'
      $pass
      rcases h with h | h
      · subst h
        simp only [h', ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [h, h', ↓reduceIte, ite_self]))
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  return name

/-- The bytes of a constant string. -/
def bytes? (t : Expr) : MetaM (Option Text) := do
  let some (_, xs) := (← instantiateMVars t).consumeMData.listLit? | return none
  let mut out := []
  for x in xs do
    let some ⟨_, x⟩ ← getBitVecValue? x | return none
    out := BitVec.ofNat 8 x.toNat :: out
  return some out.reverse

/-- The bytes of a constant string, if they are all ASCII. -/
def ascii? (t : Expr) : MetaM (Option (List Nat)) := do
  let some cs := (← bytes? t).map (·.map BitVec.toNat) | return none
  return if cs.all (· < 128) then some cs else none

/-- The result of the call `run s t f f init…` for all large enough `f`, and the
proof `∃ n, ∀ f, n ≤ f → run s t f f init… = done result`. -/
def foldResult? (run ctors : Name) (s t : Expr) (init : Array Expr) : TacticM (Option (Expr × Expr)) := do
  let some letters ← ascii? t | return none
  let int := mkConst ``Int
  let size (x : Expr) := mkAppOptM ``Nat.cast #[int, none, mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (toExpr 8)) x]
  let start ← mkAppM ``Prod.mk #[init[7]!, init[8]!]
  let start ← init[:7].toArray.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) start
  unless ← isDefEq start (mkApp2 (mkConst ``bytes) (← mkAppM ``Min.min #[← size s, ← size t]) (toExpr (0 : Int))) do return none
  let (sT, tT) := (← Term.exprToSyntax s, ← Term.exprToSyntax t)
  let passes := mkIdent (← provePasses run ctors)
  let small ← mkListLit (mkApp (mkConst ``BitVec) (toExpr 8)) <| letters.map fun c =>
    toExpr (BitVec.ofNat 8 (if 65 ≤ c && c ≤ 90 then c + 32 else c))
  let smallT ← Term.exprToSyntax small
  let proof ← Term.withSynthesize <| Term.elabTerm (← `(fold_result ($passes $sT $tT) (by decide) (by decide) (show ($tT).map lower = $smallT by decide))) none
  let proof ← instantiateMVars proof
  return some (mkApp2 (mkConst ``folds) small s, proof)

/-! ### Rules about the result -/

/-- Replace the string in every fact, now that `empty` says what it starts with. -/
def useEquation (h : FVarId) : TacticM Unit := do
  let gs ← (← getGoals).mapM fun g => do
    let g ← g.tryClear h
    g.withContext do
      let some e := (← getLCtx).decls.toArray.reduceOption.findRev? (fun d => d.userName.eraseMacroScopes == `empty) | throwError "no equation"
      setGoals [g]
      let e := ← Term.exprToSyntax e.toExpr
      evalTactic (← `(tactic| first
        | subst $e
        | ((simp only [List.cons.injEq, reduceCtorEq] at $e:term) <;> (try cases ‹_ ∧ _›) <;> (try cases ‹_ ∧ _›) <;> (try cases ‹_ ∧ _›) <;> (try subst_vars))
        | simp only [$e:term] at *))
      getGoals
  setGoals gs.flatten

/-- Use one result that is known to be true: the string starts with a form of
the first letter. -/
elab "fold_letter" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    let (``folds, #[t, _]) := l.getAppFnArgs | continue
    unless r.isConstOf ``Bool.true do continue
    let h ← Term.exprToSyntax d.toExpr
    let some cs ← ascii? t | continue
    let c :: _ := cs | do
      evalTactic (← `(tactic| (have empty := folds_nil _ $h)))
      return ← useEquation d.fvarId
    let big := Syntax.mkNumLit (toString (if 97 ≤ c && c ≤ 122 then c - 32 else c))
    if c == 115 then evalTactic (← `(tactic| rcases folds_s_cases _ _ $h with ⟨a, r, empty, letter, rest⟩ | ⟨r, empty, rest⟩))
    else if c == 107 then evalTactic (← `(tactic| rcases folds_k_cases _ _ $h with ⟨a, r, empty, letter, rest⟩ | ⟨r, empty, rest⟩))
    else evalTactic (← `(tactic| rcases folds_cases _ $big _ _ (by decide) $h with ⟨a, r, empty, letter, rest⟩))
    return ← useEquation d.fvarId
  throwError "no result to use"

theorem folds_known (t s x : Text) (b : Bool) (h : s = x) (e : folds t x = b) (y : Text) : ¬ y = s ∨ folds t y = b := by
  by_cases same : y = s
  · exact .inr (by rw [same, h, e])
  · exact .inl same

/-- Add what each result is if its string is one that is known to be some constant. -/
elab "fold_facts" : tactic => do
  let mut results := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``folds 2 && !e.hasLooseBVars && !results.contains e then results := results.push e
  if results.isEmpty then throwError "no result"
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    for (x, value, h) in [(a, b, pure d.toExpr), (b, a, mkEqSymm d.toExpr)] do
      let some cs ← bytes? value | continue
      if (← bytes? x).isSome then continue
      for e in results do
        let (t, y) := (e.getArg! 0, e.getArg! 1)
        let some small ← bytes? t | continue
        let result := toExpr (folds small cs)
        learn do
          let known ← mkExpectedTypeHint (← mkEqRefl result) (← mkEq (mkApp2 (mkConst ``folds) t value) result)
          if x == y then mkEqTrans (← mkCongrArg (mkApp (mkConst ``folds) t) (← h)) known
          else return mkAppN (mkConst ``folds_known) #[t, x, value, result, ← h, known, y]

/-- Consider both values of a result about a string that is not a constant. -/
elab "fold_split" : tactic => do
  for e in ← allTerms do
    let (``folds, #[_, s]) := e.getAppFnArgs | continue
    if e.hasLooseBVars || (← ascii? s).isSome then continue
    let known := (← withMainContext getLCtx).decls.toArray.reduceOption.any fun d => match d.type.eq? with
      | some (_, l, r) => l == e && (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false)
      | none => false
    if known then continue
    let x ← withMainContext <| Term.exprToSyntax e
    evalTactic (← `(tactic| cases value : $x))
    let gs ← (← getGoals).mapM fun g => do
      setGoals [g]
      let decls := (← g.getDecl).lctx.decls.toArray.reduceOption
      let some value := decls.findRev? (·.userName.eraseMacroScopes == `value) | throwError "no value"
      for d in decls do
        if d.isImplementationDetail || d.fvarId == value.fvarId || (d.type.find? (· == e)).isNone then continue
        withMainContext do
          let (d, value) := (← Term.exprToSyntax d.toExpr, ← Term.exprToSyntax value.toExpr)
          evalTactic (← `(tactic| (try simp only [$value:term, eq_self, Bool.true_eq_false, Bool.false_eq_true, not_true_eq_false,
            not_false_eq_true, true_implies, false_implies] at $d:term)))
        if (← getGoals).isEmpty then break
      getGoals
    setGoals gs.flatten
    return
  throwError "no result"

macro "fold_rule" : tactic => `(tactic| (
  apply Classical.byContradiction
  intro wrong
  (try simp only [Int.reduceToNat, eq_self] at *)
  (repeat' split_if)
  (repeat' fold_split) <;>
  (repeat' fold_letter) <;>
  (try simp only [Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Classical.not_not, ne_eq] at *) <;>
  (try subst_vars) <;>
  first
    | (exfalso; omega)
    | (simp_all [folds, same]; done)
    | (simp_all [folds, same]; omega)
    | grind [folds, same]))

end RuleFold
