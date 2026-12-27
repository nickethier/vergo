import Contract
import TextSearch
open Vergo

-- Some steps only matter for one of the Go releases.
set_option linter.unusedSimpArgs false

/-! The rolling hash -/

def rolling (p : BitVec 32) (xs : List (BitVec 8)) : BitVec 32 :=
  xs.foldl (fun h x => h * p + BitVec.ofNat 32 x.toNat) 0

theorem rolling_append (p : BitVec 32) (xs : List (BitVec 8)) (x : BitVec 8) :
    rolling p (xs ++ [x]) = rolling p xs * p + BitVec.ofNat 32 x.toNat := by
  simp [rolling]

theorem hash_cons (p : BitVec 32) (x : BitVec 8) (xs : List (BitVec 8)) :
    rolling p (x :: xs) = p ^ xs.length * BitVec.ofNat 32 x.toNat + rolling p xs := by
  have general (h : BitVec 32) : xs.foldl (fun h x => h * p + BitVec.ofNat 32 x.toNat) h =
      p ^ xs.length * h + rolling p xs := by
    unfold rolling
    induction xs generalizing h with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * p + _)]
      grind
  change xs.foldl _ (0 * p + BitVec.ofNat 32 x.toNat) = _
  rw [show 0 * p + BitVec.ofNat 32 x.toNat = BitVec.ofNat 32 x.toNat by simp]
  exact general _

/-- Dropping the first byte of a window and adding one at the end. -/
theorem hash_roll (p : BitVec 32) (x y : BitVec 8) (xs : List (BitVec 8)) :
    rolling p (x :: xs) * p + BitVec.ofNat 32 y.toNat - p ^ (xs.length + 1) * BitVec.ofNat 32 x.toNat =
      rolling p (xs ++ [y]) := by
  rw [hash_cons, rolling_append]
  generalize rolling p xs = h
  generalize BitVec.ofNat 32 x.toNat = a
  generalize BitVec.ofNat 32 y.toNat = b
  grind

theorem square_pow (a : BitVec 32) (n : Nat) : (a * a) ^ n = a ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ]; grind

theorem take_succ (xs : List (BitVec 8)) (i : Nat) (inside : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [(xs[i]?).getD 0] := by
  rw [List.take_succ, List.getElem?_eq_getElem inside, Option.toList_some, Option.getD_some]

def window (xs : List (BitVec 8)) (i n : Nat) := (xs.take (i + n)).drop i

theorem window_cons (xs : List (BitVec 8)) (i n : Nat) (inside : i + n < xs.length) :
    window xs i (n + 1) = (xs[i]?).getD 0 :: window xs (i + 1) n := by
  unfold window
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem?_eq_getElem (show i < xs.length by omega), show i + (n + 1) = i + 1 + n by omega]

theorem window_append (xs : List (BitVec 8)) (i n : Nat) (inside : i + n < xs.length) :
    window xs i (n + 1) = window xs i n ++ [(xs[i + n]?).getD 0] := by
  unfold window
  rw [← Nat.add_assoc, take_succ _ _ inside, List.drop_append_of_le_length (by simp; omega)]

theorem window_length (xs : List (BitVec 8)) (i n : Nat) (inside : i + n ≤ xs.length) :
    (window xs i n).length = n := by
  simp [window]; omega

theorem hash_window (p : BitVec 32) (xs : List (BitVec 8)) (i n : Nat) (some : 0 < n)
    (inside : i + n < xs.length) :
    rolling p (window xs i n) * p + BitVec.ofNat 32 ((xs[i + n]?).getD 0).toNat -
      p ^ n * BitVec.ofNat 32 ((xs[i]?).getD 0).toNat = rolling p (window xs (i + 1) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [window_cons xs i m (by omega), window_append xs (i + 1) m (by omega), ← hash_roll,
    window_length _ _ _ (by omega), show i + 1 + m = i + (m + 1) by omega]

theorem window_eq (xs ys : List (BitVec 8)) (i : Nat) :
    window xs i ys.length = ys ↔ ys <+: xs.drop i := by
  rw [window, List.drop_take, List.prefix_iff_eq_take, Nat.add_sub_cancel_left]
  exact eq_comm

/-! What indexText returns -/

def Clean (xs ys : List (BitVec 8)) (i : Nat) : Prop := ∀ j, j < i → ¬ ys <+: xs.drop j

theorem prefix_room {xs ys : List (BitVec 8)} {i : Nat} (some : 0 < ys.length)
    (start : ys <+: xs.drop i) : i + ys.length ≤ xs.length := by
  have := start.length_le
  simp only [List.length_drop] at this
  omega

theorem prefix_of_split {xs ys rest : List (BitVec 8)} {i : Nat} (_ : i ≤ xs.length)
    (whole : xs.take i ++ ys ++ rest = xs) : ys <+: xs.drop i := by
  refine ⟨rest, List.append_cancel_left (as := xs.take i) ?_⟩
  rw [← List.append_assoc, whole, List.take_append_drop]

theorem indexText_none {xs ys : List (BitVec 8)} (some : 0 < ys.length)
    (clean : Clean xs ys (xs.length + 1 - ys.length)) : indexText xs ys = -1 := by
  rcases indexText_spec xs ys with ⟨same, _⟩ | ⟨i, _, room, _, _, _, whole⟩
  · exact same
  · exact absurd (prefix_of_split (by omega) whole) (clean i (by omega))

theorem indexText_at {xs ys : List (BitVec 8)} {i : Nat} (clean : Clean xs ys i)
    (start : ys <+: xs.drop i) (inside : i ≤ xs.length) : indexText xs ys = i := by
  rcases indexText_spec xs ys with ⟨_, no⟩ | ⟨k, same, room, _, before, _, whole⟩
  · exact absurd (start.isInfix.trans (List.drop_suffix i xs).isInfix) no
  · rw [same]
    rcases Nat.lt_trichotomy i k with low | rfl | high
    · exact absurd start (before i low)
    · rfl
    · exact absurd (prefix_of_split (by omega) whole) (clean k high)

/-- The search of the rest of a string without a match before i. -/
theorem indexText_drop {xs ys : List (BitVec 8)} {i : Nat} (some : 0 < ys.length) (inside : i ≤ xs.length)
    (clean : Clean xs ys i) :
    indexText xs ys = if indexText (xs.drop i) ys < 0 then -1 else i + indexText (xs.drop i) ys := by
  rcases indexText_spec (xs.drop i) ys with ⟨same, no⟩ | ⟨k, same, room, _, before, _, whole⟩
  · rw [same, if_pos (by decide)]
    apply indexText_none some
    intro j _ start
    by_cases low : j < i
    · exact clean j low start
    · apply no
      rw [show j = i + (j - i) by omega, ← List.drop_drop] at start
      exact start.isInfix.trans (List.drop_suffix _ _).isInfix
  · rw [same, if_neg (by omega)]
    simp only [List.length_drop] at room
    rw [← Int.natCast_add]
    apply indexText_at _ _ (by omega)
    · intro j low start
      by_cases early : j < i
      · exact clean j early start
      · apply before (j - i) (by omega)
        rwa [List.drop_drop, show i + (j - i) = j by omega]
    · rw [← List.drop_drop]
      exact prefix_of_split (by simp; omega) whole

theorem indexText_empty (xs : List (BitVec 8)) : indexText xs [] = 0 :=
  indexText_at (i := 0) (fun _ low => absurd low (by omega)) (List.nil_prefix) (by omega)

theorem indexText_self (xs : List (BitVec 8)) : indexText xs xs = 0 :=
  indexText_at (i := 0) (fun _ low => absurd low (by omega)) (List.prefix_refl _) (by omega)

theorem byte_prefix (xs : List (BitVec 8)) (c : BitVec 8) (i : Nat) : [c] <+: xs.drop i ↔ xs[i]? = some c := by
  have first : xs[i]? = (xs.drop i)[0]? := by simp
  rw [first]
  cases xs.drop i <;> simp [eq_comm]

/-- Go passes a text of one byte to the search for a byte. -/
theorem indexText_byte (xs : List (BitVec 8)) (c : BitVec 8) : indexText xs [c] = indexByte xs c := by
  rcases indexByte_spec xs c with ⟨same, no⟩ | ⟨i, same, inside, _, before, whole⟩
  · rw [same]
    refine indexText_none (by simp) fun j _ start => no ?_
    exact List.mem_of_getElem? ((byte_prefix xs c j).mp start)
  · rw [same]
    refine indexText_at (fun j low start => before ?_) ((byte_prefix xs c i).mpr ?_) (by omega)
    · rw [byte_prefix] at start
      exact List.mem_of_getElem? ((List.getElem?_take_of_lt low).trans start)
    · rw [← whole, List.getElem?_append_right (by simp; omega)]
      simp [show i - min i xs.length = 0 by omega]

theorem int_wrap (w : Nat) (x : Int) (fits : 2 * Target.intLimit ≤ 2 ^ w)
    (low : -(Target.intLimit : Int) ≤ x) (high : x < Target.intLimit) : (BitVec.ofInt w x).toInt = x := by
  have fits : ((2 * Target.intLimit : Nat) : Int) ≤ (2 ^ w : Nat) := by exact_mod_cast fits
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-! IndexRabinKarp -/

-- The multiplier in the hash.
local notation "prime" => (16777619 : BitVec 32)

theorem odd_bit (w m : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (small : m < Target.intLimit) (wide : 1 < w) :
    ((BitVec.ofInt w m) &&& (BitVec.ofInt w 1)).toInt = (m % 2 : Nat) := by
  have two : 2 ^ 1 < 2 ^ w := Nat.pow_lt_pow_right (by omega) wide
  have value : ((BitVec.ofInt w m) &&& (BitVec.ofInt w 1)).toNat = m % 2 := by
    rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ w),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w), Nat.and_one_is_mod]
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

/-- The second loop of hashStr computes the power by squaring. -/
theorem power_loop (sep : List (BitVec 8)) (h : BitVec 32) (fuel m : Nat) (pow sq : BitVec 32)
    (small : m < Target.intLimit) (enough : m < fuel) :
    Callee3.Callee0.run sep fuel true h m pow sq = .done h (pow * sq ^ m) := by
  induction fuel generalizing m pow sq with
  | zero => omega
  | succ f ih =>
    rw [Callee3.Callee0.run, Callee3.Callee0.step, if_pos rfl]
    by_cases zero : m = 0
    · subst zero
      simp
    · have half : ((m : Int) >>> (1 : Nat)) = (m / 2 : Nat) := by
        rw [Int.shiftRight_eq_div_pow]; omega
      rw [if_pos (by omega), odd_bit _ m (by decide) small (by decide), half]
      by_cases odd : m % 2 = 1
      · rw [if_pos (by omega)]
        simp only
        rw [ih _ _ _ (by omega) (by omega), square_pow, BitVec.mul_assoc]
        congr 2
        rw [show m = 2 * (m / 2) + 1 by omega, show (2 * (m / 2) + 1) / 2 = m / 2 by omega, BitVec.pow_succ, BitVec.mul_comm]
      · rw [if_neg (by omega)]
        simp only
        rw [ih _ _ _ (by omega) (by omega), square_pow, show 2 * (m / 2) = m by omega]

theorem hash_loop (sep : List (BitVec 8)) (small : sep.length < Target.intLimit) (fuel i : Nat)
    (inside : i ≤ sep.length) (enough : sep.length - i + sep.length + 1 < fuel) :
    Callee3.Callee0.run sep fuel false (rolling prime (sep.take i)) i 0 0 =
      .done (rolling prime sep) (prime ^ sep.length) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee3.Callee0.run, Callee3.Callee0.step, if_neg (by decide)]
    by_cases more : i < sep.length
    · rw [if_pos (by omega), if_pos (by omega)]
      simp only [Int.toNat_natCast]
      rw [← rolling_append, ← take_succ _ _ more, int_wrap _ _ (by decide) (by omega) (by omega),
        show (1 : Int) + i = (i + 1 : Nat) by omega]
      exact ih _ (by omega) (by omega)
    · rw [if_neg (by omega)]
      simp only
      rw [power_loop _ _ _ _ _ _ small (by omega), List.take_of_length_le (by omega),
        show ∀ a : BitVec 32, 1 * a = a from fun a => by simp]

theorem hash_text (sep : List (BitVec 8)) (small : sep.length < Target.intLimit) (fuel : Nat)
    (enough : 2 * sep.length + 1 < fuel) :
    Callee3.Callee0.implementation sep fuel = .done (rolling prime sep) (prime ^ sep.length) := by
  exact hash_loop sep small fuel 0 (by omega) (by omega)

theorem clean_succ {xs ys : List (BitVec 8)} {i : Nat} (clean : Clean xs ys i) (no : ¬ ys <+: xs.drop i) :
    Clean xs ys (i + 1) := by
  intro j low
  by_cases same : j = i
  · exact same ▸ no
  · exact clean j (by omega)

/-- The main loop of IndexRabinKarp. The window ends before byte i + n. -/
theorem slide_loop (xs ys : List (BitVec 8)) (budget : Nat) (some : 0 < ys.length)
    (small : xs.length < Target.intLimit) (fuel i : Nat) (inside : i + ys.length ≤ xs.length)
    (clean : Clean xs ys (i + 1)) (enough : xs.length - (i + ys.length) < fuel) :
    Callee3.run xs ys budget fuel true (rolling prime (window xs i ys.length)) (i + ys.length : Nat)
      (rolling prime ys) (prime ^ ys.length) ys.length = .done (indexText xs ys) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee3.run, Callee3.step, if_pos rfl]
    by_cases more : i + ys.length < xs.length
    · have back : ((i + ys.length : Nat) : Int) - ys.length = i := by omega
      have ahead : (1 : Int) + (i + ys.length : Nat) = (i + 1 + ys.length : Nat) := by omega
      have next : ((i + 1 + ys.length : Nat) : Int) - ys.length = (i + 1 : Nat) := by omega
      have wrapped {w : Nat} (x : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (low : x ≤ xs.length) :=
        int_wrap w x fits (by omega) (by omega)
      rw [if_pos (by omega), if_pos (by omega)]
      simp only [back, ahead]
      rw [wrapped i (by decide) (by omega), wrapped (i + 1 + ys.length) (by decide) (by omega)]
      simp only [next]
      rw [wrapped (i + 1) (by decide) (by omega), if_pos (by omega)]
      simp only [Int.toNat_natCast]
      rw [hash_window _ _ _ _ some more,
        show List.drop (i + 1) (List.take (i + 1 + ys.length) xs) = window xs (i + 1) ys.length from rfl]
      have step := ih (i + 1) (by omega)
      by_cases equal : window xs (i + 1) ys.length = ys
      · rw [if_pos (by rw [equal]), if_pos (by omega), if_pos equal]
        exact congrArg _ (indexText_at clean ((window_eq ..).mp equal) (by omega)).symm
      · rw [if_pos (c := 0 ≤ _ ∧ _) (by omega), if_neg equal, ite_self]
        exact step (clean_succ clean fun start => equal ((window_eq ..).mpr start)) (by omega)
    · rw [if_neg (by omega)]
      simp only
      rw [indexText_none some]
      intro j low
      exact clean j (by omega)

theorem first_loop (xs ys : List (BitVec 8)) (budget : Nat) (some : 0 < ys.length)
    (small : xs.length < Target.intLimit) (fuel i : Nat) (inside : i ≤ ys.length)
    (room : ys.length ≤ xs.length) (enough : xs.length - i + 1 < fuel) :
    Callee3.run xs ys budget fuel false (rolling prime (xs.take i)) i
      (rolling prime ys) (prime ^ ys.length) ys.length = .done (indexText xs ys) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Callee3.run, Callee3.step, if_neg (by decide)]
    by_cases more : i < ys.length
    · rw [if_pos (by omega), if_pos (by omega)]
      simp only [Int.toNat_natCast]
      rw [← rolling_append, ← take_succ _ _ (by omega), int_wrap _ _ (by decide) (by omega) (by omega),
        show (1 : Int) + i = (i + 1 : Nat) by omega]
      exact ih _ (by omega) (by omega)
    · have same : i = ys.length := by omega
      subst same
      rw [if_neg (by omega), if_pos (c := 0 ≤ 0 ∧ _) (by omega)]
      simp only [Int.toNat_natCast, Int.toNat_zero, List.drop_zero]
      have whole : xs.take ys.length = window xs 0 ys.length := by simp [window]
      have start := window_eq xs ys 0
      rw [← whole, List.drop_zero] at start
      by_cases equal : xs.take ys.length = ys
      · rw [if_pos (by rw [equal]), if_pos equal]
        exact congrArg _ (indexText_at (i := 0) (fun _ low => absurd low (by omega)) (start.mp equal) (by omega)).symm
      · rw [if_neg (c := List.take _ _ = ys) equal, ite_self, whole]
        have slide := slide_loop xs ys budget some small f 0 (by omega)
          (fun j low => by rw [show j = 0 by omega]; exact fun h => equal (start.mpr h)) (by omega)
        rwa [Nat.zero_add] at slide

theorem rabin_karp (xs ys : List (BitVec 8)) (some : 0 < ys.length) (room : ys.length ≤ xs.length)
    (small : xs.length < Target.intLimit) (fuel : Nat) (enough : xs.length + ys.length + 1 < fuel) :
    Callee3.implementation xs ys fuel = .done (indexText xs ys) := by
  rw [Callee3.implementation, Callee3.entry, hash_text ys (by omega) fuel (by omega)]
  exact first_loop xs ys fuel some small fuel 0 (by omega) room (by omega)

/-! Index -/

theorem prefix_byte {xs ys : List (BitVec 8)} {i : Nat} (start : ys <+: xs.drop i) (k : Nat)
    (inside : k < ys.length) : (xs[i + k]?).getD 0 = (ys[k]?).getD 0 := by
  obtain ⟨rest, split⟩ := start
  rw [← List.getElem?_drop, ← split, List.getElem?_append_left inside]

/-- The bytes that IndexByteString searches, from a to the last place for a match. -/
theorem mem_part {xs : List (BitVec 8)} {a t k j : Nat} (after : a ≤ j) (low : j < a + k) (fits : j < t)
    (inside : j < xs.length) : (xs[j]?).getD 0 ∈ ((xs.take t).drop a).take k := by
  apply List.mem_of_getElem? (i := j - a)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show a + (j - a) = j by omega,
    List.getElem?_take_of_lt fits, List.getElem?_eq_getElem inside, Option.getD_some]

/-- A hash search of the rest gives the answer for the whole string. -/
theorem hash_rest {xs ys : List (BitVec 8)} {i w : Nat} (some : 0 < ys.length) (room : i + ys.length ≤ xs.length)
    (small : xs.length < Target.intLimit) (fits : 2 * Target.intLimit ≤ 2 ^ w)
    (clean : Clean xs ys i) (budget : Nat) (enough : 2 * xs.length + 1 < budget) :
    Run.bind (ran3 (Callee3.implementation ((xs.take xs.length).drop i) ys budget))
      (fun r => if r < 0 then Step.done (-1) else Step.done (BitVec.ofInt w (i + r)).toInt) .panic .exhausted =
      .done (indexText xs ys) := by
  rw [List.take_length, rabin_karp _ _ some (by simp; omega) (by simp; omega) _ (by simp; omega),
    indexText_drop some (by omega) clean]
  simp only [ran3, Run.bind]
  split
  · rfl
  · rcases indexText_spec (xs.drop i) ys with ⟨same, _⟩ | ⟨k, same, low, _⟩
    · omega
    · rw [List.length_drop] at low
      rw [int_wrap _ _ fits (by omega) (by omega)]

/- The loop of Index in Go 1.27 is the second of two loops in Go 1.26. There the
   state of the model starts with a flag that is true in this loop. These
   definitions hide the difference, and first picks the one that fits the model. -/

/-- The state at the head of the loop, when it looks at byte i. -/
def head (xs ys : List (BitVec 8)) (i fails : Int) : Step := by
  first
    | exact .next i fails ys.length ((ys[0]?).getD 0) ((ys[1]?).getD 0) (xs.length - ys.length + 1 : Nat)
    | exact .next true i fails ys.length ((ys[0]?).getD 0) ((ys[1]?).getD 0) (xs.length - ys.length + 1 : Nat)

/-- The rest of the run after a step. -/
def resume (xs ys : List (BitVec 8)) (budget fuel : Nat) (result : Step) : Step := by
  first
    | exact match result with
        | .next a0 a1 a2 a3 a4 a5 => run xs ys budget fuel a0 a1 a2 a3 a4 a5
        | other => other
    | exact match result with
        | .next a0 a1 a2 a3 a4 a5 a6 => run xs ys budget fuel a0 a1 a2 a3 a4 a5 a6
        | other => other

/-- One turn of the loop. -/
def turn (xs ys : List (BitVec 8)) (budget : Nat) (i fails : Int) : Step := by
  first
    | exact step xs ys budget i fails ys.length ((ys[0]?).getD 0) ((ys[1]?).getD 0) (xs.length - ys.length + 1 : Nat)
    | exact step xs ys budget true i fails ys.length ((ys[0]?).getD 0) ((ys[1]?).getD 0)
        (xs.length - ys.length + 1 : Nat)

theorem resume_done (xs ys : List (BitVec 8)) (budget fuel : Nat) (r : Int) :
    resume xs ys budget fuel (.done r) = .done r := rfl

theorem resume_turn (xs ys : List (BitVec 8)) (budget fuel : Nat) (i fails : Int) :
    resume xs ys budget (fuel + 1) (head xs ys i fails) =
      resume xs ys budget fuel (turn xs ys budget i fails) := rfl

/-- What a turn of the loop does after a place without a match: it moves on, or
    leaves the rest to the hash search. The result is right in both cases, so the
    rule for choosing does not matter. -/
theorem after_miss (xs ys : List (BitVec 8)) (budget : Nat) (some : 0 < ys.length) (room : ys.length ≤ xs.length)
    (small : xs.length < Target.intLimit) (large : 2 * xs.length + 1 < budget) (fuel i w : Nat) (fails : Int)
    (fits : 2 * Target.intLimit ≤ 2 ^ w) (clean : Clean xs ys i) (many : Prop) [Decidable many]
    (next : resume xs ys budget fuel (head xs ys i fails) = .done (indexText xs ys)) :
    resume xs ys budget fuel
      (if many then
        if (i : Int) < (xs.length - ys.length + 1 : Nat) then
          Run.bind (ran3 (Callee3.implementation ((xs.take xs.length).drop i) ys budget))
            (fun r => if r < 0 then Step.done (-1) else Step.done (BitVec.ofInt w (i + r)).toInt) .panic .exhausted
        else head xs ys i fails
      else head xs ys i fails) = .done (indexText xs ys) := by
  by_cases switch : many ∧ i < xs.length - ys.length + 1
  · have low : (i : Int) < (xs.length - ys.length + 1 : Nat) := by omega
    rw [if_pos switch.1, if_pos low, hash_rest some (by omega) small fits clean budget large, resume_done]
  · by_cases enough : many
    · rw [if_pos enough, if_neg fun low => switch ⟨enough, by omega⟩]
      exact next
    · rw [if_neg enough]
      exact next

/-- The code compares the second byte before the whole text. -/
theorem test_place (xs ys : List (BitVec 8)) (budget : Nat) (two : 1 < ys.length) (fuel i : Nat)
    (inside : i ≤ xs.length) (miss : Step) (clean : Clean xs ys i)
    (next : ¬ ys <+: xs.drop i → resume xs ys budget fuel miss = .done (indexText xs ys)) :
    resume xs ys budget fuel
      (if (xs[i + 1]?).getD 0 = (ys[1]?).getD 0 then
        if (xs.take (i + ys.length)).drop i = ys then Step.done i else miss
      else miss) = .done (indexText xs ys) := by
  by_cases second : (xs[i + 1]?).getD 0 = (ys[1]?).getD 0
  · rw [if_pos second]
    by_cases equal : window xs i ys.length = ys
    · rw [if_pos (c := List.drop _ _ = _) equal]
      exact congrArg _ (indexText_at clean ((window_eq ..).mp equal) inside).symm
    · rw [if_neg (c := List.drop _ _ = _) equal]
      exact next fun start => equal ((window_eq ..).mpr start)
  · rw [if_neg second]
    exact next fun start => second (prefix_byte start 1 two)

theorem search_loop (xs ys : List (BitVec 8)) (budget : Nat) (two : 2 ≤ ys.length) (room : ys.length ≤ xs.length)
    (small : xs.length < Target.intLimit) (large : 2 * xs.length + 1 < budget) (fuel i : Nat) (fails : Int)
    (clean : Clean xs ys i) (inside : i ≤ xs.length - ys.length + 1) (enough : xs.length - ys.length + 1 - i < fuel) :
    resume xs ys budget fuel (head xs ys i fails) = .done (indexText xs ys) := by
  have wrapped (w x : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (low : x ≤ xs.length) :
      (BitVec.ofInt w x).toInt = x := int_wrap w x fits (by omega) (by omega)
  have ahead (x : Nat) : (1 : Int) + x = (x + 1 : Nat) := by omega
  have sum (x y : Nat) : (x : Int) + y = (x + y : Nat) := by omega
  induction fuel generalizing i fails with
  | zero => omega
  | succ f ih =>
    rw [resume_turn, turn, step]
    try rw [if_pos (rfl : true = true)] -- the flag in Go 1.26
    by_cases more : i < xs.length - ys.length + 1
    · rw [if_pos (by omega), if_pos (by omega)]
      by_cases first : (xs[i]?).getD 0 = (ys[0]?).getD 0
      · rw [if_neg (by simpa using first)]
        simp (disch := first | decide | omega) only
          [ahead, sum i ys.length, wrapped, Int.toNat_natCast, if_neg, if_pos]
        exact test_place xs ys budget two f i (by omega) _ clean fun no =>
          after_miss xs ys budget (by omega) room small large f _ _ _ (by decide) (clean_succ clean no) _
            (ih _ _ (clean_succ clean no) (by omega) (by omega))
      · rw [if_pos (by simpa using first)]
        have clean := clean_succ clean fun start => first (prefix_byte start 0 (by omega))
        rw [ahead i, wrapped _ (i + 1) (by decide) (by omega), if_pos (by omega)]
        simp only [Int.toNat_natCast]
        generalize hit : Callee0.implementation _ _ = o
        rw [Callee0.implementation] at hit
        rcases indexByte_spec ((xs.take (xs.length - ys.length + 1)).drop (i + 1)) ((ys[0]?).getD 0) with
          ⟨same, no⟩ | ⟨k, same, fits, _, no, _⟩
        · rw [← hit, same, if_pos (by decide)]
          rw [resume_done, indexText_none (by omega)]
          intro j low start
          by_cases before : j < i + 1
          · exact clean j before start
          · refine no (List.mem_of_mem_take (i := xs.length) ?_)
            rw [← prefix_byte start 0 (by omega)]
            exact mem_part (by omega) (by omega) (by omega) (by omega)
        · rw [List.length_drop, List.length_take] at fits
          have found : ∃ j, j = i + (k + 1) ∧ i ≤ j ∧ j < xs.length - ys.length + 1 ∧ Clean xs ys j := by
            refine ⟨_, rfl, by omega, by omega, fun j low start => ?_⟩
            by_cases before : j < i + 1
            · exact clean j before start
            · refine no ?_
              rw [← prefix_byte start 0 (by omega)]
              exact mem_part (by omega) (by omega) (by omega) (by omega)
          obtain ⟨j, place, after, low, clean⟩ := found
          rw [← hit, same, if_neg (by omega), ahead k, wrapped _ (k + 1) (by decide) (by omega), sum i (k + 1), ← place,
            wrapped _ j (by decide) (by omega)]
          simp (disch := first | decide | omega) only
            [ahead, sum j ys.length, wrapped, Int.toNat_natCast, if_neg, if_pos]
          exact test_place xs ys budget two f j (by omega) _ clean fun no =>
            after_miss xs ys budget (by omega) room small large f _ _ _ (by decide) (clean_succ clean no) _
              (ih _ _ (clean_succ clean no) (by omega) (by omega))
    · rw [if_neg (by omega)]
      rw [resume_done, indexText_none (by omega)]
      intro j low
      exact clean j (by omega)

theorem proved : Contract := by
  intro s substr fuel small enough
  rw [implementation, entry]
  match substr with
  | [] => simp [indexText_empty]
  | [c] =>
    rw [indexText_byte]
    by_cases same : [c] = s
    · subst same
      simp [Callee0.implementation, indexByte, List.findIdx?_cons]
    · simp [same, Callee0.implementation]
  | c :: d :: rest =>
    generalize whole : c :: d :: rest = ys
    have two : 2 ≤ ys.length := by rw [← whole]; simp
    by_cases same : ys = s
    · subst same
      simp (disch := omega) [indexText_self, if_neg]
    · by_cases long : s.length ≤ ys.length
      · rw [indexText_none (by omega)]
        · by_cases equal : ys.length = s.length <;>
            simp (disch := first | assumption | omega) only [if_neg, if_pos]
        · intro i low start
          have only := prefix_room (by omega) start
          rw [show i = 0 by omega, List.drop_zero] at start
          exact same (start.eq_of_length (by omega))
      · simp (disch := first | assumption | decide | omega) only
          [if_neg, if_pos, int_wrap, Int.toNat_zero, Int.toNat_one,
            show (1 : Int) + (s.length - ys.length) = (s.length - ys.length + 1 : Nat) by omega]
        exact search_loop s ys fuel two (by omega) small enough fuel 0 0
          (fun _ low => absurd low (by omega)) (by omega) (by omega)
