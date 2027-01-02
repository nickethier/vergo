import RuleArithmetic

/- Proofs about sorted lists. A model has its own definitions of the sorts, in
   the namespace Vergo.Sort, and this module is compiled before any model. So its
   theorems are about any list `ys` that is a permutation of `xs` and in order,
   and its tactics look up the theorems of the model by name. -/
namespace RuleSort
open Lean Meta Elab Tactic RuleArithmetic

/-! ### What a sorted list has in common with the original -/

theorem same_length {α : Type} {xs ys : List α} (h : ys.Perm xs) : ys.length = xs.length := h.length_eq

theorem same_members {α : Type} {xs ys : List α} (h : ys.Perm xs) (x : α) : x ∈ ys ↔ x ∈ xs := h.mem_iff

theorem same_count {α : Type} [BEq α] {xs ys : List α} (h : ys.Perm xs) (x : α) : ys.count x = xs.count x := h.count_eq x

theorem same_countP {α : Type} {xs ys : List α} (h : ys.Perm xs) (p : α → Bool) : ys.countP p = xs.countP p := h.countP_eq p

theorem same_contains {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (h : ys.Perm xs) (x : α) : ys.contains x = xs.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h.mem_iff]

theorem perm_nil {α : Type} {ys : List α} (h : ys.Perm []) : ys = [] := h.eq_nil

theorem perm_single {α : Type} {ys : List α} {x : α} (h : ys.Perm [x]) : ys = [x] := h.eq_singleton

/-- A singleton keeps its exact element, including NaN payload and zero sign. -/
theorem same_single {α : Type} {xs ys : List α} (h : ys.Perm xs) (one : xs.length = 1) : ys = xs := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
  exact perm_single h

theorem getD_get {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) : (l[i]?).getD d = l[i] := by
  rw [List.getElem?_eq_getElem h]; rfl

/-- Each element of `ys` is one of `xs`. -/
theorem from_place {α : Type} {xs ys : List α} (h : ys.Perm xs) (i : Nat) (d e : α) :
    ¬ i < xs.length ∨ ∃ k, k < xs.length ∧ (ys[i]?).getD d = (xs[k]?).getD e := by
  by_cases low : i < xs.length
  · have low' : i < ys.length := by rw [h.length_eq]; exact low
    obtain ⟨k, hk, same⟩ := List.getElem_of_mem (h.mem_iff.mp (List.getElem_mem low'))
    exact .inr ⟨k, hk, by rw [getD_get low', getD_get hk, same]⟩
  · exact .inl low

/-- Each element of `xs` is one of `ys`. -/
theorem to_place {α : Type} {xs ys : List α} (h : ys.Perm xs) (i : Nat) (d e : α) :
    ¬ i < xs.length ∨ ∃ k, k < xs.length ∧ (xs[i]?).getD d = (ys[k]?).getD e := by
  have := from_place h.symm i d e
  rwa [h.length_eq] at this

/-- What holds for every element of `xs` holds for every element of `ys`. -/
theorem all_places {α : Type} {xs ys : List α} (h : ys.Perm xs) {p : α → Prop} (all : ∀ x ∈ xs, p x) :
    ∀ x ∈ ys, p x := fun x hx => all x (h.mem_iff.mp hx)

/-! ### Order -/

theorem ordered_get {α : Type} {r : α → α → Prop} {ys : List α} (h : ys.Pairwise r) {i j : Nat}
    (hi : i < ys.length) (hj : j < ys.length) (lt : i < j) : r ys[i] ys[j] := List.pairwise_iff_getElem.mp h i j hi hj lt

/-- The order of two places, as models read them. -/
theorem ordered_places {α : Type} {r : α → α → Prop} {ys : List α} (h : ys.Pairwise r) (i j n : Nat) (d e : α)
    (size : ys.length = n) : ¬ i < j ∨ ¬ j < n ∨ r ((ys[i]?).getD d) ((ys[j]?).getD e) := by
  by_cases lt : i < j
  · by_cases hj : j < n
    · have hj : j < ys.length := by omega
      exact .inr (.inr (by rw [getD_get hj, getD_get (show i < ys.length by omega)]; exact ordered_get h _ hj lt))
    · exact .inr (.inl hj)
  · exact .inl lt

theorem ordered_two {α : Type} {r : α → α → Prop} {ys : List α} (h : ys.Pairwise r) {i j : Nat} (d e : α)
    (hj : j < ys.length) (lt : i < j) : r ((ys[i]?).getD d) ((ys[j]?).getD e) := by
  rw [getD_get hj, getD_get (show i < ys.length by omega)]; exact ordered_get h _ hj lt

theorem same_place {α : Type} (l : List α) (i j : Nat) (d : α) : ¬ i = j ∨ (l[i]?).getD d = (l[j]?).getD d := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

theorem ordered_next {α : Type} {r : α → α → Prop} {ys : List α} (h : ys.Pairwise r) (i : Nat) (d : α)
    (hi : i + 1 < ys.length) : r ((ys[i]?).getD d) ((ys[i + 1]?).getD d) := by
  rw [getD_get hi, getD_get (show i < ys.length by omega)]; exact ordered_get h _ hi (by omega)

/-- The first element is not after any other. -/
theorem first_least {α : Type} {r : α → α → Prop} {xs ys : List α} (p : ys.Perm xs) (h : ys.Pairwise r)
    (refl : ∀ x ∈ xs, r x x) (d : α) : ∀ x ∈ xs, r ((ys[0]?).getD d) x := by
  intro x hx
  obtain ⟨i, hi, same⟩ := List.getElem_of_mem (p.mem_iff.mpr hx)
  subst same
  rw [getD_get (show 0 < ys.length by omega)]
  by_cases z : i = 0
  · subst z; exact refl _ hx
  · exact ordered_get h _ hi (by omega)

/-- The last element is not before any other. -/
theorem last_greatest {α : Type} {r : α → α → Prop} {xs ys : List α} (p : ys.Perm xs) (h : ys.Pairwise r)
    (refl : ∀ x ∈ xs, r x x) (d : α) : ∀ x ∈ xs, r x ((ys[ys.length - 1]?).getD d) := by
  intro x hx
  obtain ⟨i, hi, same⟩ := List.getElem_of_mem (p.mem_iff.mpr hx)
  subst same
  rw [getD_get (show ys.length - 1 < ys.length by omega)]
  by_cases z : i = ys.length - 1
  · subst z; exact refl _ hx
  · exact ordered_get h hi _ (by omega)

/-- Comparing neighbors is enough, as the loop of slices.IsSorted does. -/
theorem ordered_of_next {α : Type} {r : α → α → Prop} {ys : List α} (trans : ∀ a b c, r a b → r b c → r a c) (d : α)
    (next : ∀ i, i + 1 < ys.length → r ((ys[i]?).getD d) ((ys[i + 1]?).getD d)) : ys.Pairwise r := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj lt => ?_
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
  clear lt
  induction k with
  | zero => have := next i hj; rwa [getD_get hj, getD_get hi] at this
  | succ k ih =>
    have before : i + 1 + k < ys.length := by omega
    have step := next (i + 1 + k) hj
    rw [getD_get before, getD_get (show i + 1 + k + 1 < ys.length from hj)] at step
    exact trans _ _ _ (ih before) step

/-- Two lists in order with the same elements are equal if no two different
elements are tied. -/
theorem unique {α : Type} {r : α → α → Prop} {xs ys : List α} (p : ys.Perm xs) (h : ys.Pairwise r) (k : xs.Pairwise r)
    (anti : ∀ a b, r a b → r b a → a = b) : ys = xs :=
  List.Perm.eq_of_sorted (fun a b _ _ x y => anti a b x y) h k p

/-! ### Sorted keys of a map -/

section
variable {α β : Type} [BEq α] [LawfulBEq α] {m : List (α × β)} {ys : List α}

/-- The map has each key of the list. -/
theorem key_place (h : ys.Perm (m.map Prod.fst).eraseDups) (i : Nat) (d : α) :
    ¬ i < ys.length ∨ (m.lookup ((ys[i]?).getD d)).isSome = true := by
  by_cases low : i < ys.length
  · refine .inr (lookup_isSome.2 (mem_dedup.1 (h.mem_iff.1 ?_)))
    rw [getD_get low]; exact List.getElem_mem low
  · exact .inl low

theorem key_places (h : ys.Perm (m.map Prod.fst).eraseDups) (d : α) :
    Each 0 (ys.length : Int) fun j => (m.lookup ((ys[j]?).getD d)).isSome = true :=
  fun j _ low => (key_place h j d).resolve_left (by omega)

/-- The list has each key of the map. -/
theorem key_found (h : ys.Perm (m.map Prod.fst).eraseDups) (d : α) :
    Keys fun k => ¬ (m.lookup k).isSome = true ∨ Among 0 (ys.length : Int) fun j => (ys[j]?).getD d = k := by
  intro k
  by_cases has : (m.lookup k).isSome = true
  · obtain ⟨i, low, same⟩ := List.getElem_of_mem (h.mem_iff.2 (mem_dedup.2 (lookup_isSome.1 has)))
    exact .inr ⟨i, by omega, by omega, (getD_get low d).trans same⟩
  · exact .inl has

/-- A map has no more keys than entries. -/
theorem keys_short (h : ys.Perm (m.map Prod.fst).eraseDups) : (ys.length : Int) ≤ (m.length : Int) := by
  have short : ∀ l : List α, l.eraseDups.length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      have := length_without b l
      rw [List.eraseDups_cons, List.length_cons, List.length_cons, dedup_filter]; omega
  have := short (m.map Prod.fst)
  rw [List.length_map, ← h.length_eq] at this
  omega

theorem keys_distinct (h : ys.Perm (m.map Prod.fst).eraseDups) : ys.Pairwise fun a b => ¬ a = b :=
  (h.pairwise_iff fun ne e => ne e.symm).2 (dedup_distinct _)
end

/-! ### Comparisons that are orders, for elements of any type -/

/-- An order in which elements can be tied, without a restriction to one list. -/
def Weak {α : Type} (less : α → α → Bool) : Prop :=
  (∀ a b, less a b = true → less b a = false) ∧ (∀ a b c, less a b = false → less b c = false → less a c = false)

theorem Weak.within {α : Type} {less : α → α → Bool} (h : Weak less) (xs : List α) :
    (∀ a ∈ xs, ∀ b ∈ xs, less a b = true → less b a = false) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, less a b = false → less b c = false → less a c = false) :=
  ⟨fun a _ b _ => h.1 a b, fun a _ b _ c _ => h.2 a b c⟩

theorem weak_key {α β : Type} {less : β → β → Bool} (h : Weak less) (key : α → β) : Weak fun a b => less (key a) (key b) :=
  ⟨fun a b => h.1 (key a) (key b), fun a b c => h.2 (key a) (key b) (key c)⟩

theorem weak_reverse {α : Type} {less : α → α → Bool} (h : Weak less) : Weak fun a b => less b a :=
  ⟨fun a b => h.1 b a, fun a b c x y => h.2 c b a y x⟩

theorem weak_nat : Weak fun a b : Nat => decide (a < b) := by
  constructor <;> intros <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

theorem weak_int : Weak fun a b : Int => decide (a < b) := by
  constructor <;> intros <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at * <;> omega

theorem weak_word {w : Nat} : Weak fun a b : BitVec w => decide (a < b) := by
  constructor <;> intros <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.lt_def] at * <;> omega

theorem weak_text : Weak fun a b : Bytes => decide (a < b) := by
  refine ⟨fun a b h => ?_, fun a b c x y => ?_⟩ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  · exact fun k => text_irrefl a (text_trans h k)
  · intro h
    by_cases k : c < b
    · exact x (text_trans h k)
    · have same := text_total k y
      subst same; exact x h

theorem weak_bool : Weak fun a b : Bool => !a && b := by
  constructor <;> decide

/-- The first comparison decides, and the second one orders what the first ties. -/
theorem weak_then {α : Type} {first second : α → α → Bool} (h : Weak first) (k : Weak second) :
    Weak fun a b => first a b || !first b a && second a b := by
  have asymm := h.1; have chain := h.2; have asymm' := k.1; have chain' := k.2
  constructor
  · intro a b
    have := asymm a b; have := asymm b a; have := asymm' a b
    grind
  · intro a b c
    have := chain a b c; have := chain b c a; have := chain c a b
    have := chain c b a; have := chain b a c; have := chain a c b
    have := chain' a b c
    have := asymm a b; have := asymm b c; have := asymm a c
    grind

/-- What cmp.Compare returns, for any order. -/
theorem weak_compare {α : Type} {less : α → α → Bool} (h : Weak less) :
    Weak fun a b => decide ((if less a b then (-1 : Int) else if less b a then 1 else 0) < 0) := by
  have same : (fun a b => decide ((if less a b then (-1 : Int) else if less b a then 1 else 0) < 0)) = less := by
    funext a b
    cases less a b <;> cases less b a <;> rfl
  rwa [same]

theorem compare_then {c d : Prop} [Decidable c] [Decidable d] {y : Int} :
    ((if (if c then (-1 : Int) else if d then 1 else 0) ≠ 0 then (if c then (-1 : Int) else if d then 1 else 0) else y) < 0) =
      (c ∨ ¬ c ∧ ¬ d ∧ y < 0) := by
  by_cases h : c <;> by_cases k : d <;> simp [h, k]

theorem if_value {c : Prop} [Decidable c] {a b v : Bool} : ((if c then a else b) = v) = ((¬ c ∨ a = v) ∧ (c ∨ b = v)) := by
  by_cases h : c <;> simp [h]

theorem compare_low {c d : Prop} [Decidable c] [Decidable d] : ((if c then (-1 : Int) else if d then 1 else 0) < 0) = c := by
  by_cases h : c <;> by_cases k : d <;> simp [h, k]

/-! ### slices.Reverse -/

theorem reversed_places {α : Type} (xs : List α) (d : α) :
    Each 0 (xs.length : Int) fun j => (xs.reverse[j]?).getD d = (xs[xs.length - 1 - j]?).getD d := by
  intro j _ low
  rw [List.getElem?_reverse (by omega)]

theorem at_same {α : Type} (l : List α) (d : α) {i j : Nat} (h : i = j) : (l[i]?).getD d = (l[j]?).getD d := by rw [h]

theorem each_at {n : Int} {Q : Nat → Prop} (h : Each 0 n Q) (j : Nat) : ¬ (j : Int) < n ∨ Q j := by
  by_cases low : (j : Int) < n
  · exact .inr (h j (by omega) low)
  · exact .inl low

theorem reversed_order {α : Type} {r : α → α → Prop} {xs : List α} (h : xs.Pairwise r) :
    xs.reverse.Pairwise fun a b => r b a := List.pairwise_reverse.mpr h

/-! ### slices.Compact

These get what Compact.lean proves, which is in the model. -/

theorem shorter {α : Type} {xs ys : List α} (h : ys.Sublist xs) : ys.length ≤ xs.length := h.length_le

theorem next_differ {α : Type} (ys : List α) (d : α) (h : ∀ (i : Nat) (h : i + 1 < ys.length), ys[i]'(by omega) ≠ ys[i + 1]) :
    Each 0 ((ys.length : Int) - 1) fun j => (ys[j]?).getD d ≠ (ys[j + 1]?).getD d := by
  intro j _ low
  have low : j + 1 < ys.length := by omega
  rw [getD_get low, getD_get (show j < ys.length by omega)]; exact h j low

theorem contains_same {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} (h : ∀ a, a ∈ ys ↔ a ∈ xs) (a : α) : ys.contains a = xs.contains a := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, h]

theorem not_empty {α : Type} {xs ys : List α} (h : ∀ a, a ∈ ys ↔ a ∈ xs) : ys.length = 0 ↔ xs.length = 0 := by
  rw [List.length_eq_zero_iff, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  simp only [h]

/-! What Float.lean says about a number: where it is in the order, and whether it
is a NaN. Without a name, the law of an order has many more cases. -/
def place64 (n : Nat) : Int := if n < 9223372036854775808 then (n : Int) else ((9223372036854775808 : Nat) : Int) - (n : Int)
def place32 (n : Nat) : Int := if n < 2147483648 then (n : Int) else ((2147483648 : Nat) : Int) - (n : Int)
def none64 (n : Nat) : Prop := 9218868437227405312 < n % 9223372036854775808
def none32 (n : Nat) : Prop := 2139095040 < n % 2147483648
theorem place64_name (n : Nat) :
    (if n < 9223372036854775808 then (n : Int) else ((9223372036854775808 : Nat) : Int) - (n : Int)) = place64 n := rfl
theorem place32_name (n : Nat) : (if n < 2147483648 then (n : Int) else ((2147483648 : Nat) : Int) - (n : Int)) = place32 n := rfl
theorem none64_name (n : Nat) : (9218868437227405312 < n % 9223372036854775808) = none64 n := rfl
theorem none32_name (n : Nat) : (2139095040 < n % 2147483648) = none32 n := rfl

/-- The ascending order of float64 values puts NaNs first. The two zeros
have the same rank, but need not have the same bits. -/
def before64 (a b : BitVec 64) : Prop :=
  none64 a.toNat ∨ ¬ none64 b.toNat ∧ place64 a.toNat ≤ place64 b.toNat

theorem ordered64 {r : BitVec 64 → BitVec 64 → Prop} {ys : List (BitVec 64)}
    (h : ys.Pairwise r) (step : ∀ a b, r a b → before64 a b) : ys.Pairwise before64 :=
  h.imp fun {a b} => step a b

/-- A non-NaN at the earlier index rules out a NaN at every later index.
The indices may coincide, even if the sort is unstable. -/
theorem ranks64 {ys : List (BitVec 64)} (h : ys.Pairwise before64) (i j : Nat) (d e : BitVec 64)
    : ¬ i ≤ j ∨ ¬ j < ys.length ∨
    none64 ((ys[i]?).getD d).toNat ∨
      ¬ none64 ((ys[j]?).getD e).toNat ∧ place64 ((ys[i]?).getD d).toNat ≤ place64 ((ys[j]?).getD e).toNat := by
  by_cases le : i ≤ j
  case neg => exact .inl le
  right
  by_cases hj : j < ys.length
  case neg => exact .inl hj
  right
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [getD_get hj, getD_get hj]
    by_cases hn : none64 (ys[i]'hj).toNat
    · exact .inl hn
    · exact .inr ⟨hn, Int.le_refl _⟩
  · exact ordered_two h d e hj lt

/-! ### Search -/

/-- Close a goal about finitely many strings or numbers after the splits. -/
macro "order_close" : tactic => `(tactic| first
  | done
  | contradiction
  | omega
  | (exfalso; omega)
  | (rank_texts <;> omega)
  | (rank_texts <;> grind)
  | grind)

/-- Prove a law of a comparison, such as that it is an order. The values are
what the model compares, so splitting every condition leaves simple goals. -/
macro "order_law" : tactic => `(tactic| (
  (try simp only [place64_name, place32_name, none64_name, none32_name])
  (try simp only [ne_eq, eq_self, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, compare_then, compare_low])
  intros
  (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, Int.not_lt, Int.not_le, Nat.not_lt, Nat.not_le, ne_eq,
    Bool.not_eq_true, Bool.not_eq_false] at *)
  (repeat' split_if) <;>
  (try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, BitVec.lt_def, BitVec.le_def, BitVec.toNat_eq, ne_eq,
    Int.reduceLT, Int.reduceNeg, Int.reduceLE, not_true_eq_false, not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true,
    decide_true, decide_false] at *) <;>
  order_close))

/-- A proof of `goal` by `tactic` with its own limit of heartbeats, if it works. -/
def attempt? (goal : MetaM Expr) (tactic : TacticM Syntax) : TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  let search : TacticM (Option Expr) := do
    let goal ← Core.betaReduce (← instantiateMVars (← goal))
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    let rest ← Tactic.run (← m.mvarId!.cleanup (indirectProps := false)) (Tactic.withoutRecover do evalTactic (← tactic))
    unless rest.isEmpty do throwError "open goals"
    let proof ← instantiateMVars m
    if proof.hasSorry || proof.hasExprMVar then throwError "no proof"
    return some proof
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 40000 * 1000 }) (Term.withoutErrToSorry search))
    (fun _ => do saved.restore; return none)

/-- Whether the rule sorts something. -/
def sorting : Bool := true

/-- A sorted list in the model. -/
structure Sorted where
  list : Expr
  kind : String
  type : Expr
  args : Array Expr -- of the function, without the original
  order : Expr
  original : Expr

def sorted? (e : Expr) : Option Sorted := do
  -- Two functions that do not sort also move elements. They have no order of their own.
  match e.getAppFnArgs with
  | (``List.reverse, #[type, original]) =>
    if e.hasLooseBVars then none else return { list := e, kind := "reverse", type, args := #[], order := type, original }
  | (`Vergo.compact, #[type, _, original]) =>
    if e.hasLooseBVars then none else return { list := e, kind := "compact", type, args := #[], order := type, original }
  | _ => pure ()
  let .const (.str `Vergo.Sort kind) _ := e.getAppFn | none
  let args := e.getAppArgs
  let size := if kind == "sort" then 3 else if kind == "unstable" || kind == "stable" then 4 else 0
  if size == 0 || args.size != size || e.hasLooseBVars then none
  return { list := e, kind, type := args[0]!, args := args.pop, order := args[size - 2]!, original := args[size - 1]! }

def theoremOf (name : String) (args : Array Expr) : MetaM Expr := mkAppM (.str `Vergo.Sort name) args

def permOf (s : Sorted) : MetaM Expr :=
  if s.kind == "reverse" then mkAppM ``List.reverse_perm #[s.original] else theoremOf (s.kind ++ "_perm") (s.args.extract 1 s.args.size |>.push s.original)

/-- `∀ a b ..., p a b ...` for `n` elements. -/
def forElements (type : Expr) (n : Nat) (p : Array Expr → MetaM Expr) : MetaM Expr := do
  let names := #[`a, `b, `c].extract 0 n
  withLocalDecls (names.map fun x => (x, .default, fun _ => pure type)) fun xs => do mkForallFVars xs (← p xs)

def isTrue (f : Expr) (a b : Expr) (v : Name) : MetaM Expr := mkEq (mkApp2 f a b).headBeta (mkConst v)

theorem total_within {α : Type} {le : α → α → Bool} (xs : List α) (h : ∀ a b, le a b = false → le b a = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, le a b = false → le b a = true := fun a _ b _ => h a b

theorem trans_within {α : Type} {le : α → α → Bool} (xs : List α) (h : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, le a b = true → le b c = true → le a c = true := fun a _ b _ c _ => h a b c

/-- What was found out about comparisons. The search for facts about a loop asks
for the same ones many times. -/
initialize orderLaws : IO.Ref (Array (Expr × Bool × Option (Expr × Expr))) ← IO.mkRef #[]

/-- Proofs of the two laws that make a comparison an order, for `a < b` or `a ≤ b`. -/
def laws? (type f : Expr) (strict : Bool) : TacticM (Option (Expr × Expr)) := do
  let env ← getEnv
  -- A search that failed takes the lemmas that it added away, also those of these proofs.
  let whole (e : Expr) := (e.find? fun c => c.isConst && !env.contains c.constName!).isNone
  let usable (found : Option (Expr × Expr)) := match found with
    | some (one, two) => whole one && whole two
    | none => true
  if let some (_, _, found) := (← orderLaws.get).find? fun (g, s, found) => g == f && s == strict && usable found then return found
  let (yes, no) := if strict then (``Bool.true, ``Bool.false) else (``Bool.false, ``Bool.true)
  let search : TacticM (Option (Expr × Expr)) := do
    let some one ← attempt? (forElements type 2 fun xs => do
      mkArrow (← isTrue f xs[0]! xs[1]! yes) (← isTrue f xs[1]! xs[0]! no)) `(tactic| order_law) | return none
    let some two ← attempt? (forElements type 3 fun xs => do
      mkArrow (← isTrue f xs[0]! xs[1]! no) (← mkArrow (← isTrue f xs[1]! xs[2]! no) (← isTrue f xs[0]! xs[2]! no)))
      `(tactic| order_law) | return none
    return some (one, two)
  let found ← search
  orderLaws.modify (·.push (f, strict, found))
  return found

/-- A proof that `less` is an order in which elements can be tied. -/
def weak? (s : Sorted) : TacticM (Option Expr) := do
  let some (one, two) ← laws? s.type s.order true | return none
  let weak ← mkExpectedTypeHint (← mkAppM ``And.intro #[one, two]) (← mkAppM ``Weak #[s.order])
  let within ← mkAppM ``Weak.within #[weak, s.original]
  some <$> mkExpectedTypeHint within (← mkAppM `Vergo.Sort.Order #[s.order, s.original])

/-- A proof that the list is in order, if its comparison is one. -/
def inOrder? (s : Sorted) : TacticM (Option Expr) := do
  let f := s.order
  if s.kind != "sort" then
    let some h ← weak? s | return none
    return some (← mkAppOptM (.str `Vergo.Sort (s.kind ++ "_ordered")) #[s.type, s.args[1]!, f, s.original, h])
  let some (total, trans) ← laws? s.type f false | return none
  some <$> mkAppM `Vergo.Sort.sort_ordered #[f, s.original,
    ← mkAppOptM ``total_within #[s.type, f, s.original, total], ← mkAppOptM ``trans_within #[s.type, f, s.original, trans]]

/-- Whether different elements can never be tied, so that every way to sort gives
the same list. -/
def untied? (type r : Expr) : TacticM (Option Expr) :=
  attempt? (forElements type 2 fun xs => do
    mkArrow (mkApp2 r xs[0]! xs[1]!).headBeta (← mkArrow (mkApp2 r xs[1]! xs[0]!).headBeta (← mkEq xs[0]! xs[1]!)))
    `(tactic| order_law)

def known (name : Name) (size : Nat) : MetaM (Array LocalDecl) := do
  return (← getLCtx).decls.toArray.reduceOption.filter fun d => !d.isImplementationDetail && d.type.isAppOfArity name size

/-- What is in order: the proof, the order and the list. -/
def ordered : MetaM (Array (Expr × Expr × Expr)) := do
  return (← known ``List.Pairwise 3).map fun d => (d.toExpr, d.type.getArg! 1, d.type.getArg! 2)

/-- The definition of the model that `e` calls. -/
def callee? (e : Expr) : Option Name := match e.getAppFn with
  | .const n@(.str _ "implementation") _ => some n
  | _ => none

partial def usesSort (n : Name) : MetaM Bool := do
  let some value := ((← getEnv).find? n).bind (·.value?) | return false
  for c in value.getUsedConstants do
    if (`Vergo.Sort).isPrefixOf c || c == ``List.reverse || c == `Vergo.compact then return true
    if let .str _ "implementation" := c then if ← usesSort c then return true
  return false

/-- `e` without the empty lists to which the code adds others, as a copy does. -/
partial def withoutNil (e : Expr) : Expr := e.replace fun e =>
  if let (``HAppend.hAppend, #[_, _, _, _, a, b]) := e.getAppFnArgs then if a.isAppOf ``List.nil then some (withoutNil b) else none else none

/-- Show the sorted lists that the code makes before any loop. -/
partial def openSorts (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (pre := fun e => do
    let some n := callee? e | return .continue
    if (← getEnv).contains (n.getPrefix ++ `run) || !(← usesSort n) then return .continue
    let some e ← delta? e | return .continue
    return .visit e.headBeta)
  let e ← Meta.transform e (post := fun e => do
    if (sorted? e).isNone then return .done e
    .done <$> Meta.transform e (pre := fun e => do
      if (callee? e).isNone then return .continue
      let some e ← delta? e | return .continue
      return .visit e.headBeta))
  -- An equation would leave the old list in the conditions of the code.
  return withoutNil e

/-- The sorted lists in `es`, those inside others first. -/
def sortedLists (es : Array Expr) : Array Sorted :=
  es.foldl (init := #[]) fun out e => (argsFirst e #[]).foldl (init := out) fun out e => match sorted? e with
    | some s => if out.any (·.list == e) then out else out.push s
    | none => out

/-- The map if a list has its keys. -/
def keysOf? (l : Expr) : Option Expr := do
  let (``List.eraseDups, #[_, _, keys]) := l.getAppFnArgs | none
  let (``List.map, #[_, _, first, m]) := keys.getAppFnArgs | none
  guard (first.isAppOf ``Prod.fst)
  return m

/-- What a model reads past the end of a list. -/
def zeroOf? (type : Expr) : Option Expr :=
  match type.getAppFnArgs with
  | (``Int, _) => some (toExpr (0 : Int))
  | (``List, #[α]) => some (mkApp (mkConst ``List.nil [0]) α)
  | (``BitVec, #[w]) => some (mkApp2 (mkConst ``BitVec.ofNat) w (mkRawNatLit 0))
  | _ => none

/-- Write the comparison of neighbors as conditions on what it compares. -/
def plainOrder (h : Expr) : TacticM Expr := do
  let thms ← [``compare_then, ``compare_low, ``if_value, ``ne_eq, ``eq_self, ``not_true_eq_false, ``not_false_eq_true, ``if_true, ``if_false, ``decide_false, ``Bool.false_eq_true, ``gt_iff_lt, ``ge_iff_le,
    ``Bool.not_eq_true', ``Bool.not_eq_false', ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``not_or, ``Classical.not_and_iff_not_or_not,
    ``Classical.not_not, ``Int.not_lt, ``Int.not_le].foldlM (init := ({} : SimpTheorems)) (·.addConst ·)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (``List.Pairwise, #[α, order, l]) := (← instantiateMVars (← inferType h)).getAppFnArgs | return h
  let order ← Core.betaReduce order
  let (r, _) ← simp order ctx
  let inside ← withLocalDeclD `r (← inferType order) fun r => do mkLambdaFVars #[r] (← mkAppOptM ``List.Pairwise #[α, r, l])
  mkExpectedTypeHint (← mkEqMP (← mkCongrArg inside (← r.getProof)) h) (← mkAppOptM ``List.Pairwise #[α, r.expr, l])

/-- What is known about the result of slices.Compact: it has the same members,
and no two equal ones next to each other. In an ordered list that means no two
equal ones at all. -/
def aboutCompact (s : Sorted) : TacticM (Array Expr) := do
  let same ← mkAppM `Vergo.compact_mem #[s.original]
  let plain (h : Expr) := do mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h)))
  let mut out := #[← mkAppM ``shorter #[← mkAppM `Vergo.compact_sublist #[s.original]], ← plain same, ← plain (← mkAppM ``not_empty #[same])]
  if let some zero := zeroOf? s.type then
    out := out.push (← plain (← mkAppM ``next_differ #[s.list, zero, ← mkAppM `Vergo.compact_next #[s.original]]))
  for (h, r, l) in ← ordered do
    if l == s.original then
      if let some anti := ← untied? s.type r then
        out := out.push (← plain (← mkAppM `Vergo.compact_strict #[h, anti]))
  return out

/-- What is known about a sorted list: it has the elements of the original, and
it is in order if the comparison is an order. If the original was in that order
before and no elements are tied, nothing has changed. -/
partial def about (s : Sorted) (floats := false) : TacticM (Array Expr) := do
  if s.kind == "compact" then return ← aboutCompact s
  let perm ← permOf s
  let mut out := #[perm, ← mkAppM ``same_length #[perm]]
  for d in (← getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let .forallE _ _ (.forallE _ m p _) _ := d.type | continue
    unless m.isAppOfArity ``Membership.mem 5 && m.getArg! 3 == s.original && m.getArg! 4 == .bvar 0 do continue
    let proof ← mkAppOptM ``all_places #[none, none, none, perm, Expr.lam `x s.type (p.lowerLooseBVars 1 1) .default, d.toExpr]
    out := out.push (← mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof)))
  if let some m := keysOf? s.original then
    for lemm in [``keys_short, ``keys_distinct] do
      out := out.push (← mkAppOptM lemm #[none, none, none, none, m, none, perm])
    if let some zero := zeroOf? s.type then
      for lemm in [``key_places, ``key_found] do
        let h ← mkAppOptM lemm #[none, none, none, none, m, none, perm, zero]
        out := out.push (← mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h))))
  if s.kind == "reverse" then
    if let some zero := zeroOf? s.type then
      let h ← mkAppM ``reversed_places #[s.original, zero]
      out := out.push (← mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h))))
    for (h, _, l) in ← ordered do
      if l == s.original then
        let h ← mkAppM ``reversed_order #[h]
        out := out.push (← mkExpectedTypeHint h (← Core.betaReduce (← instantiateMVars (← inferType h))))
    return out
  let some h ← inOrder? s | return out
  let h' ← plainOrder h
  let r := (← inferType h').getArg! 1
  -- Prove the implication for the actual comparator. A custom comparison
  -- of the same type need not order floats in ascending order.
  if floats && s.type.isAppOfArity ``BitVec 1 && s.type.appArg!.nat? == some 64 then
    let goal := forElements s.type 2 fun xs => do
      mkArrow (mkApp2 r xs[0]! xs[1]!).headBeta (mkApp2 (mkConst ``before64) xs[0]! xs[1]!)
    if let some step ← attempt? goal `(tactic| (simp only [before64, place64_name, none64_name]; grind)) then
      return out.push (← mkAppM ``ordered64 #[h', step])
  out := out.push h'
  let some (before, _, _) := (← ordered).find? fun (_, r', l) => l == s.original && r' == r | return out
  let before ← mkExpectedTypeHint before (← mkAppM ``List.Pairwise #[r, s.original])
  let same? ← untied? s.type r
  let some anti := same? | return out
  return out.push (← mkAppM ``unique #[perm, h', before, anti])

/-- Put a variable in place of each sorted list and say what is known about it.
The comparison itself is then out of the way. -/
def sortStart (floats : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let opened ← g.withContext (openSorts target)
  if opened != target then replaceMainGoal [← g.withContext (g.replaceTargetDefEq opened)]
  if (sortedLists (← allTerms)).isEmpty then throwError "no sorted list"
  for _ in [0:16] do
    let some s := (sortedLists (← allTerms))[0]? | return
    for h in ← withMainContext (about s floats) do learn (pure h)
    let g ← getMainGoal
    replaceMainGoal [← g.withContext do
      let facts ← (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
        if d.isImplementationDetail then return false else isProp d.type
      return (← g.generalizeHyp #[{ expr := s.list, xName? := some (← mkFreshUserName `ys) }] (facts.map (·.fvarId))).2.2]

elab "sort_start" : tactic => sortStart false

/-- Keep sign bits folded while splitting on the guards in the Go code. -/
elab "sort_float_start" : tactic => do
  sortStart true
  unless (← withMainContext ordered).any (fun (_, r, _) => r.isConstOf ``before64) do
    throwError "no ascending float64 order"
  evalTactic (← `(tactic| try simp only [place64_name, none64_name] at *))

/-- The sorted lists that have a name, each with that name. -/
def named : MetaM (Array (Expr × Expr)) := do
  return (← getLCtx).decls.toArray.reduceOption.filterMap fun d =>
    if let some v := d.value? then (sorted? v).map fun s => (s.list, d.toExpr) else none

/-- `e` with the names of sorted lists that have one. -/
def useNames (e : Expr) : MetaM Expr := do
  let names ← named
  -- A list can have the name of another one in it.
  return names.foldl (init := withoutNil e) fun e (l, name) => e.replace fun x => if x == l then some name else none

/-- Prove something with a name for each sorted list in `code`. -/
partial def withNames (code : Array Expr) (use : TacticM Expr) : TacticM Expr := do
  let some s := (sortedLists (← code.mapM (useNames ·)))[0]? | use
  let proofs ← about s
  withLetDecl `sorted (← inferType s.list) s.list fun ys => do
    let rec learning (proofs : List Expr) : TacticM Expr := do
      let proof :: proofs := proofs | withNames code use
      let type := (← inferType proof).replace fun x => if x == s.list then some ys else none
      return .app (← withLocalDeclD `known type fun h => do mkLambdaFVars #[h] (← learning proofs)) proof
    mkLetFVars #[ys] (← learning proofs.toList)

/-- Keep only what is known about the lists with names. -/
partial def forgetLists (g : MVarId) : MetaM MVarId := do
  let some d := (← g.getDecl).lctx.decls.toArray.reduceOption.find? fun d => (d.value?.bind sorted?).isSome | return g
  forgetLists (← g.withContext (g.clearValue d.fvarId))

/-- The places at which the list is read: the whole term, the index and the default. -/
def reads (terms : Array Expr) (l : Expr) : Array (Expr × Expr × Expr) :=
  terms.foldl (init := #[]) fun out e => Id.run do
    let (``Option.getD, #[_, get, d]) := e.getAppFnArgs | return out
    let (``GetElem?.getElem?, #[_, _, _, _, _, l', i]) := get.getAppFnArgs | return out
    if l' != l || e.hasLooseBVars || out.any (·.1 == e) then return out
    return out.push (e, i, d)

macro "sort_clean" : tactic => `(tactic| try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false',
  Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, gt_iff_lt, compare_low] at *)

/-- `¬ y < x` for each `x ≤ y` about texts, which is how Lean defines it. Code that
looks for texts in the wrong order compares them with `<`. -/
def textsBefore (e : Expr) : Expr := e.replace fun e =>
  match e.getAppFnArgs with
  | (``LE.le, #[t, .app (.app (.const ``List.instLE _) byte) less, x, y]) =>
    some (mkNot (mkApp4 (mkConst ``LT.lt [0]) t (mkApp2 (mkConst ``List.instLT [0]) byte less) y x))
  | _ => none

/-- The parts of ordered lists, such as the first few elements, are in order too.
This also says how long they are. -/
def orderedParts (lists : Array (Expr × Expr × Expr)) : TacticM (Array (Expr × Expr × Expr)) := do
  let mut out := lists
  for e in ← allTerms do
    if e.hasLooseBVars then continue
    let (part, size, l) ← match e.getAppFnArgs with
      | (``List.take, #[α, n, l]) => pure (mkAppM ``List.take_sublist #[n, l], mkAppOptM ``List.length_take #[α, n, l], l)
      | (``List.drop, #[α, n, l]) => pure (mkAppM ``List.drop_sublist #[n, l], mkAppOptM ``List.length_drop #[α, n, l], l)
      | _ => continue
    let some (h, r, _) := out.find? (·.2.2 == l) | continue
    out := out.push (← withMainContext do mkAppM ``List.Pairwise.sublist #[← part, h], r, e)
    learn size
  return out

/-- Say which of the elements that the goal reads are in order. -/
elab "sort_facts" : tactic => do
  let lists ← withMainContext ordered
  let places ← withMainContext (known ``Each 3)
  if lists.isEmpty && places.isEmpty then throwError "no sorted list"
  -- What holds at each place of a list that is reversed or without repetitions.
  let terms ← allTerms
  for d in places do
    let .lam _ _ q _ := d.type.getArg! 2 | continue
    let some (l, _) := (q.find? fun e => e.isAppOfArity ``GetElem?.getElem? 7 && e.getArg! 6 == .bvar 0).map fun e => (e.getArg! 5, e) | continue
    if l.hasLooseBVars then continue
    let at_ := reads terms l
    unless at_.size ≤ 6 do continue
    for (_, i, _) in at_ do
      learn do
        let fact ← mkAppM ``each_at #[d.toExpr, i]
        mkExpectedTypeHint fact (← Core.betaReduce (← instantiateMVars (← inferType fact)))
  -- Reads of a list at one place, with that place written in two ways.
  if !places.isEmpty then
    let terms ← allTerms
    let lists := terms.foldl (init := #[]) fun ls e =>
      if e.isAppOfArity ``GetElem?.getElem? 7 && !(e.getArg! 5).hasLooseBVars && !ls.contains (e.getArg! 5) then ls.push (e.getArg! 5) else ls
    for l in lists do
      let at_ := reads terms l
      unless 1 < at_.size && at_.size ≤ 6 do continue
      for k in [:at_.size] do
        for m in [:k] do
          let ((_, i, d), (_, j, _)) := (at_[m]!, at_[k]!)
          if let some same ← linear? (← withMainContext <| mkEq i j) then
            learn (mkAppM ``at_same #[l, d, same])
  for (h, r, l) in ← orderedParts lists do
    let places := reads (← allTerms) l
    unless 1 < places.size && places.size ≤ 6 do continue
    for k in [:places.size] do
      for m in [:k] do
        let ((_, i, d), (_, j, _)) := (places[m]!, places[k]!)
        if (← linear? (← withMainContext <| mkAppM ``Ne #[i, j])).isNone then learn (mkAppM ``same_place #[l, i, j, d])
    for (_, i, d) in places do
      for (_, j, e) in places do
        if i == j then continue
        if r.isConstOf ``before64 then
          learn (mkAppM ``ranks64 #[h, i, j, d, e])
          continue
        -- Two indexes in the wrong order give nothing.
        if (← linear? (← withMainContext <| mkAppM ``LE.le #[j, i])).isSome then continue
        let n ← withMainContext <| mkAppM ``List.length #[l]
        if let some low ← linear? (← withMainContext <| mkAppM ``LT.lt #[i, j]) then
          if let some high ← linear? (← withMainContext <| mkAppM ``LT.lt #[j, n]) then
            learn do
              let fact ← mkAppM ``ordered_two #[h, d, e, high, low]
              mkExpectedTypeHint fact (textsBefore (← Core.betaReduce (← instantiateMVars (← inferType fact))))
            continue
        learn do
          let fact ← mkAppM ``ordered_places #[h, i, j, n, d, e, ← mkEqRefl n]
          mkExpectedTypeHint fact (textsBefore (← Core.betaReduce (← instantiateMVars (← inferType fact))))
  for d in ← withMainContext (known ``List.Perm 3) do
    let (ys, xs) := (d.type.getArg! 1, d.type.getArg! 2)
    if lists.any (fun (_, r, l) => l == ys && r.isConstOf ``before64) && !(reads terms xs).isEmpty then
      let one ← withMainContext do mkEq (← mkAppM ``List.length #[xs]) (mkNatLit 1)
      if let some proof ← linear? one then
        replaceBy (mkAppM ``same_single #[d.toExpr, proof])
        return
    let some m := keysOf? (d.type.getArg! 2) | continue
    for (_, i, z) in reads (← allTerms) (d.type.getArg! 1) do
      learn (mkAppOptM ``key_place #[none, none, none, none, m, none, d.toExpr, i, z])
  evalTactic (← `(tactic| sort_clean))

/-- Say where each element of a sorted list was in the original that the rule
also reads, and the other way around. This leaves one goal for each choice of
the places that are inside the lists. -/
elab "sort_places" : tactic => do
  let terms ← allTerms
  let mut names := #[]
  for d in ← withMainContext (known ``List.Perm 3) do
    let (ys, xs) := (d.type.getArg! 1, d.type.getArg! 2)
    for (list, lemm) in [(reads terms xs, ``to_place), (reads terms ys, ``from_place)] do
      if list.size > 4 then continue
      for (_, i, e) in list do
        let h ← withMainContext do mkAppM lemm #[d.toExpr, i, e, e]
        let name ← mkFreshUserName `place
        let (_, g) ← (← (← getMainGoal).assert name (← withMainContext <| inferType h) h).intro1P
        replaceMainGoal [g]
        names := names.push (mkIdent name)
  if names.isEmpty then throwError "no elements"
  for h in names do
    evalTactic (← `(tactic| all_goals (rcases $h:ident with outside | ⟨place, inside, same⟩)))

/-- Prove what is left once the facts are known. -/
macro "sort_settle" : tactic => `(tactic| (
  (try sort_facts) <;> (repeat' split_if) <;>
  (try simp only [Int.reduceLT, Int.reduceNeg, Int.reduceLE, not_true_eq_false, not_false_eq_true, or_false, or_true] at *) <;>
  first | contradiction | omega | (exfalso; omega) | (rank_texts <;> omega) | (rank_texts <;> grind) | settle))

/-- Forget what holds for all elements, which grind would repeat for each one. -/
elab "forget_elements" : tactic => do
  let g ← getMainGoal
  let old ← g.withContext do
    (← getLCtx).decls.toArray.reduceOption.filterM fun d => do
      if d.isImplementationDetail || !(← isProp d.type) then return false
      return d.type.isForall && !d.type.isArrow || d.type.isAppOf ``List.Pairwise || d.type.isAppOf ``List.Perm
  replaceMainGoal [← g.tryClearMany (old.map (·.fvarId))]

/-- As sort_settle, for goals that follow from the facts about single elements. -/
macro "sort_quick" : tactic => `(tactic| (
  (try sort_facts) <;> forget_elements <;> (repeat' split_if) <;> first | contradiction | omega | (exfalso; omega) | grind))

/-- Replace statements about the members of a sorted list by ones about the original. -/
elab "sort_members" : tactic => do
  let perms ← withMainContext (known ``List.Perm 3)
  let sames ← withMainContext do return (← getLCtx).decls.toArray.reduceOption.filter fun d =>
    match d.type with
    | .forallE _ _ (.app (.app (.const ``Iff _) a) b) _ => a.isAppOf ``Membership.mem && b.isAppOf ``Membership.mem
    | _ => false
  if perms.isEmpty && sames.isEmpty then throwError "no sorted list"
  for d in sames do
    let h ← withMainContext <| Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| try simp only [contains_same $h, $h:term] at *))
  for d in perms do
    let h ← withMainContext <| Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| try simp only [same_members $h, same_count $h, same_countP $h, same_contains $h] at *))

/-- Prove a rule about sorted lists whose conditions have been split. -/
macro "sort_rule" : tactic => `(tactic| first
  | (sort_quick; done)
  | (sort_places <;> first | (exfalso; omega) | (sort_quick; done))
  | ((try add_facts) <;> sort_settle; done)
  | ((try add_facts) <;> sort_places <;> first | (exfalso; omega) | (sort_settle; done))
  | ((try sort_members) <;> first | done | grind))

/-- Expose NaN tests to the arithmetic solver only after collecting position
facts. They are comparisons on the bits, unlike numeric equality on floats. -/
macro "sort_float_finish" : tactic => `(tactic| (
  (try omega) <;> (try sort_facts) <;> (try simp only [none64] at *) <;> omega))

end RuleSort
