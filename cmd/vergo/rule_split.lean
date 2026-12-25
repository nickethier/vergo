import RuleArithmetic

/- What Go's string searches and strings.Split return, for proofs of Go rules.

   The rule prover shows that the loop in the source of strings.Split returns
   `pieces`. Proofs then cut the string at its first separators, so that a rule
   is about the parts and no longer about a loop. -/
namespace RuleSplit
open Lean Meta Elab Tactic RuleArithmetic

abbrev Text := List (BitVec 8)

/-- The position of the first `c`, or -1. The model has its own copy. -/
def index (s : Text) (c : BitVec 8) : Int :=
  match s.findIdx? (· == c) with
  | some i => i
  | none => -1

def before (c : BitVec 8) (s : Text) : Text := s.takeWhile (· != c)
def after (c : BitVec 8) (s : Text) : Text := (s.dropWhile (· != c)).drop 1

/-- Cut `s` at the first `m` separators. -/
def pieces (c : BitVec 8) : Nat → Text → List Text
  | 0, s => [s]
  | m + 1, s => if c ∈ s then before c s :: pieces c m (after c s) else [s]

theorem cut (c : BitVec 8) (s : Text) (h : c ∈ s) : before c s ++ c :: after c s = s ∧ c ∉ before c s := by
  induction s with
  | nil => simp at h
  | cons d s ih =>
    by_cases e : d = c
    · subst e; simp [before, after]
    · have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      constructor
      · simpa [before, after, e] using this.1
      · simpa [before, after, e, Ne.symm e] using this.2

theorem index_append (c : BitVec 8) (a b : Text) (h : c ∉ a) : index (a ++ c :: b) c = a.length := by
  have : (a ++ c :: b).findIdx? (· == c) = some a.length := by
    induction a with
    | nil => simp [List.findIdx?_cons]
    | cons d a ih =>
      simp only [List.mem_cons, not_or] at h
      simp [List.findIdx?_cons, Ne.symm h.1, ih h.2]
  rw [index, this]

theorem index_none (c : BitVec 8) (s : Text) (h : c ∉ s) : index s c = -1 := by
  have : s.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x m
    simp only [beq_eq_false_iff_ne]
    exact fun e => h (e ▸ m)
  rw [index, this]

theorem count_split (c : BitVec 8) (s : Text) (h : c ∈ s) :
    s.count c = (after c s).count c + 1 ∧ s.length = (before c s).length + (after c s).length + 1 := by
  have ⟨e, n⟩ := cut c s h
  constructor
  · conv => lhs; rw [← e]
    rw [List.count_append, List.count_cons_self, List.count_eq_zero.mpr n, Nat.zero_add]
  · conv => lhs; rw [← e]
    simp; omega

/-- A limit past the number of separators changes nothing. -/
theorem pieces_min (c : BitVec 8) (k : Nat) (s : Text) : pieces c (min k s.length) s = pieces c k s := by
  suffices ∀ m k s, m ≤ k → (m = k ∨ s.count c ≤ m) → pieces c m s = pieces c k s from
    this _ _ _ (Nat.min_le_left ..) (by have := List.count_le_length (a := c) (l := s); omega)
  intro m
  induction m with
  | zero =>
    intro k s _ h
    rcases h with rfl | h
    · rfl
    · have : c ∉ s := List.count_eq_zero.mp (by omega)
      cases k <;> simp [pieces, this]
  | succ m ih =>
    intro k s le h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [pieces]
    split
    · rename_i mem
      have := count_split c s mem
      rw [ih k (after c s) (by omega) (by omega)]
    · rfl

theorem pieces_length (c : BitVec 8) (s : Text) : (pieces c (s.count c) s).length = s.count c + 1 := by
  generalize h : s.count c = n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have mem : c ∈ s := List.count_pos_iff.mp (by omega)
    have := count_split c s mem
    simp only [pieces, if_pos mem, List.length_cons, ih (after c s) (by omega)]

/-- What the search says about a string. -/
theorem index_cases (c : BitVec 8) (s : Text) :
    (c ∉ s ∧ index s c = -1) ∨ (c ∈ s ∧ index s c = (before c s).length ∧
      s.length = (before c s).length + (after c s).length + 1 ∧
      s.take (before c s).length = before c s ∧ s.drop ((before c s).length + 1) = after c s) := by
  by_cases h : c ∈ s
  · have ⟨e, n⟩ := cut c s h
    have i := index_append c _ (after c s) n
    have t : (before c s ++ c :: after c s).take (before c s).length = before c s := by simp
    have d : (before c s ++ c :: after c s).drop ((before c s).length + 1) = after c s := by simp [List.drop_append]
    rw [e] at i t d
    exact .inr ⟨h, i, (count_split c s h).2, t, d⟩
  · exact .inl ⟨h, index_none c s h⟩
theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
theorem index_self (s : Text) (c : BitVec 8) : (if [c] = s then 0 else index s c) = index s c := by
  split
  · rename_i same
    subst same
    simp [index, List.findIdx?_cons]
  · rfl

theorem index_found (s : Text) (c : BitVec 8) : (0 ≤ index s c) = (c ∈ s) := by
  rcases index_cases c s with ⟨h, e⟩ | ⟨h, e, _⟩ <;> simp [h, e]
theorem index_missing (s : Text) (c : BitVec 8) : (index s c < 0) = ¬ c ∈ s := by
  rcases index_cases c s with ⟨h, e⟩ | ⟨h, e, _⟩ <;> simp [h, e]
theorem index_is_missing (s : Text) (c : BitVec 8) : (index s c = -1) = ¬ c ∈ s := by
  rcases index_cases c s with ⟨h, e⟩ | ⟨h, e, _⟩ <;> simp [h, e]

theorem index_range (c : BitVec 8) (s : Text) : -1 ≤ index s c ∧ index s c < s.length := by
  rcases index_cases c s with ⟨_, e⟩ | ⟨_, e, l, _⟩ <;> omega

theorem toNat_one_add (n : Nat) : Int.toNat (1 + n) = n + 1 := by omega
theorem count_le (c : BitVec 8) (s : Text) : s.count c ≤ s.length := List.count_le_length

theorem all_cases (c : BitVec 8) (s : Text) :
    (c ∉ s ∧ pieces c (s.count c) s = [s] ∧ s.count c = 0) ∨
      ∃ a b, a ++ c :: b = s ∧ c ∉ a ∧ pieces c (s.count c) s = a :: pieces c (b.count c) b ∧ s.count c = b.count c + 1 := by
  by_cases h : c ∈ s
  · have n := (count_split c s h).1
    have ⟨e, m⟩ := cut c s h
    exact .inr ⟨_, _, e, m, by rw [n]; simp [pieces, h], n⟩
  · have n := List.count_eq_zero.mpr h
    exact .inl ⟨h, by rw [n]; rfl, n⟩

theorem some_cases (c : BitVec 8) (k : Nat) (s : Text) :
    (c ∉ s ∧ pieces c (k + 1) s = [s]) ∨ ∃ a b, a ++ c :: b = s ∧ c ∉ a ∧ pieces c (k + 1) s = a :: pieces c k b := by
  by_cases h : c ∈ s
  · have ⟨e, m⟩ := cut c s h
    exact .inr ⟨_, _, e, m, by simp [pieces, h]⟩
  · exact .inl ⟨h, by simp [pieces, h]⟩

theorem pieces_zero (c : BitVec 8) (s : Text) : pieces c 0 s = [s] := rfl
theorem pieces_some (c : BitVec 8) (k : Nat) (s : Text) : 1 ≤ (pieces c k s).length := by
  cases k <;> simp only [pieces] <;> (try split) <;> simp

theorem pieces_most (c : BitVec 8) (k : Nat) (s : Text) : (pieces c k s).length ≤ k + 1 ∧ (pieces c k s).length ≤ s.length + 1 := by
  induction k generalizing s with
  | zero => simp [pieces]
  | succ k ih =>
    simp only [pieces]
    split
    · rename_i h
      have := ih (after c s)
      have := count_split c s h
      simp only [List.length_cons]
      omega
    · simp

/-- How many parts there are. -/
theorem all_sizes (c : BitVec 8) (s : Text) :
    (pieces c (s.count c) s).length = s.count c + 1 ∧ s.count c ≤ s.length := ⟨pieces_length c s, count_le c s⟩
theorem some_sizes (c : BitVec 8) (k : Nat) (s : Text) : 1 ≤ (pieces c k s).length ∧
    (pieces c k s).length ≤ k + 1 ∧ (pieces c k s).length ≤ s.length + 1 := ⟨pieces_some c k s, pieces_most c k s⟩

/-- A part is no longer than the string. -/
theorem part_length (c : BitVec 8) (k : Nat) (s : Text) (i : Nat) : ((pieces c k s)[i]?.getD []).length ≤ s.length := by
  induction k generalizing s i with
  | zero => cases i <;> simp [pieces]
  | succ k ih =>
    simp only [pieces]
    split
    · rename_i h
      have size := (count_split c s h).2
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.getD_some]; omega
      | succ i => have := ih (after c s) i; simp only [List.getElem?_cons_succ]; omega
    · cases i <;> simp

/-- Only the last part can contain the separator, if there was a limit. -/
theorem part_clean_before (c : BitVec 8) (k : Nat) (s : Text) (i : Nat) (small : i < k) : c ∉ (pieces c k s)[i]?.getD [] := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
    simp only [pieces]
    split
    · rename_i h
      cases i with
      | zero => simpa using (cut c s h).2
      | succ i => simpa using ih (after c s) i (by omega)
    · cases i <;> simp [*]

theorem part_clean (c : BitVec 8) (s : Text) (i : Nat) : c ∉ (pieces c (s.count c) s)[i]?.getD [] := by
  generalize h : s.count c = n
  induction n generalizing s i with
  | zero => cases i <;> simp [pieces, List.count_eq_zero.mp h]
  | succ n ih =>
    have mem : c ∈ s := List.count_pos_iff.mp (by omega)
    have := count_split c s mem
    simp only [pieces, if_pos mem]
    cases i with
    | zero => simpa using (cut c s mem).2
    | succ i => simpa using ih (after c s) i (by omega)

/-- Linear arithmetic knows lengths but not lists. -/
theorem part_empty (c : BitVec 8) (k : Nat) (s : Text) (i : Nat) :
    ((pieces c k s)[i]?.getD [] = []) = (((pieces c k s)[i]?.getD []).length = 0) := by simp

/-- Add what is known about each part that is mentioned. -/
elab "part_facts" : tactic => do
  for e in ← allTerms do
    let (``Option.getD, #[_, get, _]) := e.getAppFnArgs | continue
    let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
    let (``pieces, #[c, k, s]) := l.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    learn (mkAppM ``part_length #[c, k, s, i])
    if k.isAppOf ``List.count then learn (mkAppM ``part_clean #[c, s, i])

/-- There is only one first separator. -/
theorem same_cut (c : BitVec 8) (a b x y : Text) (e : a ++ c :: b = x ++ c :: y) (h : c ∉ a) (k : c ∉ x) : a = x ∧ b = y := by
  induction a generalizing x with
  | nil => cases x with
    | nil => simpa using e
    | cons d x => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; simp [e.1] at k
  | cons d a ih => cases x with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at e; simp [e.1] at h
    | cons f x =>
      simp only [List.cons_append, List.cons.injEq] at e
      simp only [List.mem_cons, not_or] at h k
      have := ih x e.2 h.2 k.2
      exact ⟨by rw [e.1, this.1], this.2⟩

/-- Add how large the results of searches are. -/
elab "search_sizes" : tactic => do
  for e in ← allTerms do
    if e.isAppOfArity ``List.count 4 then
      if ← withMainContext do isDefEq (← inferType e.appArg!) (mkConst ``RuleSplit.Text) then
        learn (mkAppM ``RuleSplit.count_le #[e.getArg! 2, e.appArg!])
    if e.isAppOfArity ``RuleSplit.index 2 then learn (mkAppM ``RuleSplit.index_range #[e.appArg!, e.appFn!.appArg!])

/-- Write everything about strings in one way. -/
macro "tidy_text" : tactic => `(tactic| (
  try simp only [pieces_zero, List.length_cons, List.length_nil, List.length_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
    List.mem_cons, not_or, index_self, index_found, index_missing, index_is_missing, ge_iff_le, gt_iff_lt, ne_eq, Classical.not_not, true_or, or_true,
    List.count_append, List.count_cons_self, List.append_cancel_left_eq, List.cons.injEq, true_and, and_true, false_or, or_false,
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, not_true_eq_false, not_false_eq_true, not_false_eq_true, false_and, and_false,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.false_eq_true, eq_self, List.not_mem_nil, false_implies, true_implies,
    Int.reduceToNat, Int.zero_add, Nat.zero_add] at *))

/-- Use that two strings with one first separator have the same parts. -/
elab "same_cuts" : tactic => withMainContext do
  let locals := (← getLCtx).decls.toArray.reduceOption.filter (!·.isImplementationDetail)
  for e in locals do
    let some (_, l, r) := (← instantiateMVars e.type).eq? | continue
    let (``HAppend.hAppend, #[_, _, _, _, a, x]) := l.getAppFnArgs | continue
    let (``HAppend.hAppend, #[_, _, _, _, b, y]) := r.getAppFnArgs | continue
    unless x.isAppOfArity ``List.cons 3 && y.isAppOfArity ``List.cons 3 && x.getArg! 1 == y.getArg! 1 do continue
    let missing (s : Expr) : TacticM (Option Expr) := do
      let type ← mkAppM ``Not #[← mkAppM ``Membership.mem #[s, x.getArg! 1]]
      for h in locals do if ← isDefEq h.type type then return some h.toExpr
      return none
    let some h ← missing a | continue
    let some k ← missing b | continue
    learn (mkAppM ``same_cut #[x.getArg! 1, a, x.getArg! 2, b, y.getArg! 2, e.toExpr, h, k])
    let g ← (← getMainGoal).clear e.fvarId
    replaceMainGoal [g]
    evalTactic (← `(tactic| (rename_i both; obtain ⟨one, two⟩ := both; (try subst one); (try subst two))))
    return
  throwError "no equal strings"

/-- Drop the wrapping from numbers that are small enough. -/
macro "plain_sizes" : tactic => `(tactic| try simp (discharger := omega) only [wrap] at *)

macro "close_text" : tactic => `(tactic| (
  tidy_text <;> (repeat (same_cuts <;> tidy_text)) <;> plain_sizes <;>
  first | done | omega | (simp_all; done) | (simp_all; omega) | grind))

/-- Cut a string at its first separator. -/
elab "cut_text" : tactic => do
  let some e := (← allTerms).find? (·.isAppOfArity ``pieces 3) | throwError "nothing to cut"
  let (c, k, s) := (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  let cases ← withMainContext do
    if k.isAppOf ``List.count then return mkApp2 (mkConst ``all_cases) c s
    match k.nat? with
    | some (n + 1) =>
      let proof := mkApp3 (mkConst ``some_cases) c (toExpr n) s
      let same (x : Expr) := x.isAppOfArity ``pieces 3 && x.getArg! 2 == s
      mkExpectedTypeHint proof ((← inferType proof).replace fun x => if same x then some e else none)
    | _ => throwError "unknown limit"
  let name ← mkFreshUserName `cases
  let (_, g) ← (← (← getMainGoal).assert name (← withMainContext (inferType cases)) cases).intro1P
  replaceMainGoal [g]
  let h := mkIdent name
  if k.isAppOf ``List.count then
    evalTactic (← `(tactic| (rcases $h:ident with ⟨out, same, none⟩ | ⟨a, b, whole, clean, same, more⟩ <;>
      simp only [same] at * <;> clear same <;> (try subst whole))))
  else
    evalTactic (← `(tactic| (rcases $h:ident with ⟨out, same⟩ | ⟨a, b, whole, clean, same⟩ <;>
      simp only [same] at * <;> clear same <;> (try subst whole))))

/-- Prove a goal about the parts of strings. -/
syntax "text_rule" num : tactic
macro_rules
  | `(tactic| text_rule $n) => do
    let k := n.getNat
    if k == 0 then `(tactic| close_text)
    else `(tactic| first | (close_text; done) | (cut_text <;> tidy_text <;> text_rule $(quote (k - 1))))

end RuleSplit
