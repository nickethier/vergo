import RuleText
import RuleSplit

/- What strings.ReplaceAll returns when the old text is a constant of one byte.

   Go counts how often this byte is in the string, asks for the memory for the
   result, and panics if an int cannot hold its size. Then it copies the string
   up to each of these bytes and writes the new text in place of the byte. The
   result is `replace`. This is proved here once, for a copy of the function as
   Vergo models it. A proof of a rule has to show that an int can hold the size,
   unless the new text has at most one byte. -/
namespace RuleReplace
open Lean Meta Elab Tactic RuleArithmetic RuleText

/-- What `strings.ReplaceAll(s, c, new)` returns. -/
def replace (c : BitVec 8) (new s : Text) : Text := s.flatMap fun b => if b = c then new else [b]

/-- strings.ReplaceAll does not panic. -/
def Fits (new s : Text) : Prop :=
  (s.length : Int) ≤ 9223372036854775807 ∧ (new.length : Int) ≤ 9223372036854775807 ∧
    ((new.length : Int) ≤ 1 ∨ (s.length : Int) * (new.length : Int) ≤ 9223372036854775807)

theorem replace_append (c : BitVec 8) (new s t : Text) : replace c new (s ++ t) = replace c new s ++ replace c new t := by simp [replace]
theorem replace_missing (c : BitVec 8) (new s : Text) (h : c ∉ s) : replace c new s = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    unfold replace at this ⊢
    rw [List.flatMap_cons, this, if_neg (Ne.symm h.1)]; rfl
theorem replace_cut (c : BitVec 8) (new s : Text) (h : c ∈ s) :
    replace c new s = RuleSplit.before c s ++ new ++ replace c new (RuleSplit.after c s) := by
  have ⟨e, n⟩ := RuleSplit.cut c s h
  conv => lhs; rw [← e]
  rw [replace_append, replace_missing _ _ _ n, List.append_assoc]
  simp [replace]

/-! ### The function, as Vergo models it -/

section
variable {S : Type} (next : Text → Int → Int → Int → S) (done : Text → S) (panic : S)

/-- One pass of the loop. -/
def goStep (new : Text) (find : Text → Int) (s_ s0 : Text) (s1 s2 s3 : Int) : S :=
  (if 0 ≤ s1 ∧ s1 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (if 0 ≤ s1 ∧ s1 ≤ (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat
    (s_.length : Int))).drop (Int.toNat s1))))).toInt ∧ (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat
    s1))))).toInt ≤ (s_.length : Int) then (if (BitVec.ofInt 64 (1 + s2)).toInt < s3 then (next ((s0 ++ ((s_.take (Int.toNat (BitVec.ofInt 64 (s1 +
    (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s1))))).toInt)).drop (Int.toNat s1))) ++ new) (BitVec.ofInt 64
    (1 + (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s1))))).toInt)).toInt (BitVec.ofInt 64 (1 + s2)).toInt
    s3) else (if 0 ≤ (BitVec.ofInt 64 (1 + (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s1))))).toInt)).toInt
    ∧ (BitVec.ofInt 64 (1 + (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s1))))).toInt)).toInt ≤ (s_.length :
    Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then (done (((s0 ++ ((s_.take (Int.toNat (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length
    : Int))).drop (Int.toNat s1))))).toInt)).drop (Int.toNat s1))) ++ new) ++ ((s_.take (Int.toNat (s_.length : Int))).drop
    (Int.toNat (BitVec.ofInt 64 (1 + (BitVec.ofInt 64 (s1 + (find ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat s1))))).toInt)).toInt))))
    else panic)) else panic) else panic)

/-- What Go does before it. -/
def goStart (many k : Int) (s_ : Text) : S :=
     (if many = 0 then (done s_) else (if (BitVec.ofInt 64 ((s_.length : Int) + (BitVec.ofInt 64 (many * k)).toInt)).toInt < 0 then panic else (if 0 < 
    many then (next ([] : List (BitVec 8)) 0 0 many) else (if 0 ≤ 0 ∧ 0 ≤ (s_.length : Int) ∧ (s_.length : Int) ≤ (s_.length : Int) then 
    (done (([] : List (BitVec 8)) ++ ((s_.take (Int.toNat (s_.length : Int))).drop (Int.toNat 0)))) else panic)))) 

theorem wrap (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := RuleSplit.wrap x h

omit next done panic in
/-- The part of a string up to its next `c`, and the rest. -/
theorem parts (c : BitVec 8) (new s : Text) (start k : Nat) (left : (s.drop start).count c = k + 1) : ∃ a : Text,
    RuleSplit.index (s.drop start) c = a.length ∧ (s.take (start + a.length)).drop start = a ∧ (s.drop (start + a.length + 1)).count c = k ∧
    start + a.length + 1 ≤ s.length ∧ replace c new (s.drop start) = a ++ new ++ replace c new (s.drop (start + a.length + 1)) := by
  have h : c ∈ s.drop start := List.count_pos_iff.mp (by omega)
  have ⟨e, free⟩ := RuleSplit.cut c _ h
  have ⟨n, l⟩ := RuleSplit.count_split c _ h
  have r := replace_cut c new _ h
  rw [List.length_drop] at l
  have d : s.drop (start + (RuleSplit.before c (s.drop start)).length + 1) = RuleSplit.after c (s.drop start) := by
    rw [Nat.add_assoc, ← List.drop_drop]
    generalize s.drop start = t at *
    generalize RuleSplit.before c t = a at *
    generalize RuleSplit.after c t = b at *
    subst e; simp [List.drop_append]
  have t : (s.take (start + (RuleSplit.before c (s.drop start)).length)).drop start = RuleSplit.before c (s.drop start) := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
    generalize s.drop start = t at *
    generalize RuleSplit.before c t = a at *
    generalize RuleSplit.after c t = b at *
    subst e; simp
  refine ⟨_, ?_, t, by rw [d]; omega, by omega, by rw [d]; exact r⟩
  clear d t l r
  generalize s.drop start = u at *
  generalize RuleSplit.before c u = a at *
  generalize RuleSplit.after c u = b at *
  subst e; exact RuleSplit.index_append _ _ _ free

variable {c : BitVec 8} {new s : Text} {find : Text → Int} (hf : ∀ t, find t = RuleSplit.index t c) {run : Nat → Text → Int → Int → Int → S}
  (size : (s.length : Int) ≤ 9223372036854775807)
  (goes : ∀ f s0 s1 s2 s3 t0 t1 t2 t3, goStep next done panic new find s s0 s1 s2 s3 = next t0 t1 t2 t3 → run (f + 1) s0 s1 s2 s3 = run f t0 t1 t2 t3)
  (ends : ∀ f s0 s1 s2 s3 r, goStep next done panic new find s s0 s1 s2 s3 = done r → run (f + 1) s0 s1 s2 s3 = done r)
include hf size goes ends

theorem loop (k start i : Nat) (left : (s.drop start).count c = k + 1) (text : Text) (all : i + (k + 1) ≤ s.length) (f : Nat) (hk : k < f) :
    run f text start i ((i + (k + 1) : Nat) : Int) = done (text ++ replace c new (s.drop start)) := by
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  induction k generalizing start i text f with
  | zero =>
    obtain ⟨a, place, cut, count, most, whole⟩ := parts c new s start _ left
    have w1 : (BitVec.ofInt 64 ((start : Int) + (a.length : Int))).toInt = ((start + a.length : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    have w2 : (BitVec.ofInt 64 (1 + ((start + a.length : Nat) : Int))).toInt = ((start + a.length + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    have w3 : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    refine ends _ _ _ _ _ _ ?_
    unfold goStep
    simp only [Int.toNat_natCast, List.take_length, hf, place, w1, w2, w3, cut]
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), whole, replace_missing c new (s.drop _) (List.count_eq_zero.mp count)]
    simp only [List.append_assoc]
  | succ k ih =>
    obtain ⟨a, place, cut, count, most, whole⟩ := parts c new s start _ left
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have w1 : (BitVec.ofInt 64 ((start : Int) + (a.length : Int))).toInt = ((start + a.length : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    have w2 : (BitVec.ofInt 64 (1 + ((start + a.length : Nat) : Int))).toInt = ((start + a.length + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    have w3 : (BitVec.ofInt 64 (1 + (i : Int))).toInt = ((i + 1 : Nat) : Int) := by rw [wrap _ (by omega)]; omega
    have := ih (start + a.length + 1) (i + 1) count (text ++ a ++ new) (by omega) f (by omega)
    rw [show i + 1 + (k + 1) = i + (k + 1 + 1) by omega] at this
    rw [whole, ← List.append_assoc, ← List.append_assoc, ← this]
    refine goes _ _ _ _ _ _ _ _ _ ?_
    unfold goStep
    simp only [Int.toNat_natCast, List.take_length, hf, place, w1, w2, w3, cut]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]

/-- Go's strings.ReplaceAll returns `replace`. -/
theorem replaces {k : Int} (hk : k = (new.length : Int) - 1) (fits : Fits new s) (whole : Nat → S)
    (h1 : ∀ f r, goStart next done panic (s.count c : Nat) k s = done r → whole f = done r)
    (h2 : ∀ f t0 t1 t2 t3, goStart next done panic (s.count c : Nat) k s = next t0 t1 t2 t3 → whole f = run f t0 t1 t2 t3)
    (f : Nat) (hf' : s.length ≤ f) : whole f = done (replace c new s) := by
  have most : s.count c ≤ s.length := List.count_le_length
  cases n : s.count c with
  | zero =>
    rw [replace_missing _ _ _ (List.count_eq_zero.mp n)]
    exact h1 _ _ (by rw [goStart, if_pos (by omega)])
  | succ m =>
    have room : -9223372036854775808 ≤ ((m + 1 : Nat) : Int) * k ∧ 0 ≤ (s.length : Int) + ((m + 1 : Nat) : Int) * k ∧
        (s.length : Int) + ((m + 1 : Nat) : Int) * k ≤ 9223372036854775807 := by
      have ⟨_, _, limit⟩ := fits
      rcases Nat.lt_or_ge 1 new.length with big | tiny
      · have a : ((m + 1 : Nat) : Int) * k ≤ (s.length : Int) * k := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have b : (0 : Int) ≤ ((m + 1 : Nat) : Int) * k := Int.mul_nonneg (by omega) (by omega)
        have e : (s.length : Int) * k = (s.length : Int) * new.length - s.length := by rw [hk, Int.mul_sub, Int.mul_one]
        have limit := limit.resolve_left (by omega)
        omega
      · rcases (by omega : k = 0 ∨ k = -1) with e | e <;> rw [e] <;> omega
    have := loop next done panic hf size goes ends m 0 0 (by simpa using n) [] (by omega) f (by omega)
    rw [Nat.zero_add] at this
    rw [h2 f [] 0 0 ((m + 1 : Nat) : Int) ?_]
    · exact this
    · rw [goStart, n, if_neg (by omega), wrap (((m + 1 : Nat) : Int) * k) (by omega), wrap _ (by omega), if_neg (by omega), if_pos (by omega)]
end

/-! ### Rules about the result -/

theorem mem_replace (c d : BitVec 8) (new s : Text) : d ∈ replace c new s ↔ (d ∈ s ∧ d ≠ c) ∨ (d ∈ new ∧ c ∈ s) := by
  unfold replace
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, h⟩
    split at h
    · rename_i e; subst e; exact .inr ⟨h, hb⟩
    · rename_i e; rw [List.mem_singleton] at h; subst h; exact .inl ⟨hb, e⟩
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · exact ⟨d, h, by rw [if_neg e]; exact List.mem_singleton.mpr rfl⟩
    · exact ⟨c, e, by rw [if_pos rfl]; exact h⟩

theorem replace_length (c : BitVec 8) (new s : Text) :
    ((replace c new s).length : Int) = s.length + (s.count c : Int) * ((new.length : Int) - 1) ∧ s.count c ≤ s.length := by
  refine ⟨?_, List.count_le_length⟩
  induction s with
  | nil => simp [replace]
  | cons b s ih =>
    unfold replace at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.count_cons, List.length_cons]
    by_cases e : b = c
    · subst e
      rw [if_pos rfl, if_pos (by simp), Int.natCast_add (s.count b), Int.add_mul]; omega
    · rw [if_neg e, if_neg (by simpa using e)]
      simp only [List.length_singleton, Nat.add_zero]; omega

theorem replace_free {c : BitVec 8} {new : Text} (h : c ∉ new) (s : Text) : c ∉ replace c new s := by
  rw [mem_replace]; rintro (⟨_, e⟩ | ⟨e, _⟩)
  · exact e rfl
  · exact h e
theorem replace_at {c : BitVec 8} {new : Text} (h : c ∉ new) (s : Text) (i : Nat) :
    i < (replace c new s).length → (((replace c new s)[i]?).getD 0).toNat ≠ c.toNat := by
  intro k e
  rw [List.getElem?_eq_getElem k, Option.getD_some] at e
  have m := List.getElem_mem k
  rw [BitVec.eq_of_toNat_eq e] at m
  exact replace_free h s m

/-- Where a byte of the result comes from. -/
noncomputable def origin (c : BitVec 8) (new s : Text) (i : Nat) : Nat :=
  open Classical in if h : ∃ j, j < s.length ∧ (s[j]?).getD 0 = ((replace c new s)[i]?).getD 0 then h.choose else 0

/-- A byte of the result is one of the string or of the new text. -/
theorem replace_from {c : BitVec 8} {new : Text} {P : Nat → Prop} (all : ∀ b ∈ new, P b.toNat) (s : Text) (i : Nat) :
    i < (replace c new s).length → P (((replace c new s)[i]?).getD 0).toNat ∨
      (origin c new s i < s.length ∧ ((s[origin c new s i]?).getD 0).toNat = (((replace c new s)[i]?).getD 0).toNat) := by
  intro k
  have e : ((replace c new s)[i]?).getD 0 = (replace c new s)[i] := by rw [List.getElem?_eq_getElem k, Option.getD_some]
  have m := List.getElem_mem k
  rw [← e, mem_replace] at m
  rcases m with ⟨m, _⟩ | ⟨m, _⟩
  · right
    have ⟨j, l, h⟩ := List.mem_iff_getElem.mp m
    have h : ∃ j, j < s.length ∧ (s[j]?).getD 0 = ((replace c new s)[i]?).getD 0 :=
      ⟨j, l, by rw [List.getElem?_eq_getElem l, Option.getD_some, h]⟩
    rw [origin, dif_pos h]
    exact ⟨h.choose_spec.1, congrArg _ h.choose_spec.2⟩
  · exact .inl (all _ m)
theorem replace_same (c : BitVec 8) (s : Text) : replace c [c] s = s := by
  by_cases h : c ∈ s
  · unfold replace
    induction s with
    | nil => rfl
    | cons b s ih =>
      have ih : s.flatMap (fun b => if b = c then [c] else [b]) = s := by
        by_cases k : c ∈ s
        · exact ih k
        · exact replace_missing c [c] s k
      rw [List.flatMap_cons, ih]
      split <;> simp_all
  · exact replace_missing _ _ _ h

theorem fits_few {new s : Text} {a b : Int} (ha : (s.length : Int) ≤ a) (hb : (new.length : Int) ≤ b)
    (most : a ≤ 9223372036854775807 ∧ b ≤ 9223372036854775807 ∧ a * b ≤ 9223372036854775807) : Fits new s :=
  ⟨by omega, by omega, .inr (Int.le_trans (Int.mul_le_mul ha hb (by omega) (by omega)) most.2.2)⟩

/-- Say with `∈` whether a search found something. -/
macro "found_bytes" : tactic => `(tactic| try simp only [RuleSplit.index_self, RuleSplit.index_found, RuleSplit.index_missing, RuleSplit.index_is_missing,
  ge_iff_le, gt_iff_lt, ne_eq, Classical.not_not, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false] at *)

/-- Prove that a byte is not in a text. -/
macro "byte_missing" : tactic => `(tactic| first
  | assumption
  | decide
  | (found_bytes; first | assumption | (simp only [mem_replace]; first | decide | (simp_all; done))))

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

/-- Add what is known about each result. -/
elab "replace_facts" : tactic => do
  let mut found := false
  for e in (← allTerms).reverse do
    let (``replace, #[c, new, s]) := e.getAppFnArgs | continue
    if e.hasLooseBVars then continue
    found := true
    learn do
      let proof := mkApp3 (mkConst ``replace_length) c new s
      let type ← inferType proof
      -- The length of a constant is a number.
      let some (_, bytes) := new.listLit? | return proof
      let size ← mkAppM ``List.length #[new]
      mkExpectedTypeHint proof (type.replace fun x => if x == size then some (toExpr bytes.length) else none)
    let all ← allTerms
    let bytesOf (t : Expr) (use : Expr → TacticM Unit) : TacticM Unit := do
      for x in all do
        let (``Option.getD, #[_, get, _]) := x.getAppFnArgs | continue
        let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
        if l == t && !i.hasLooseBVars then use i
    if let some (_, bytes) := new.listLit? then
      let values ← withMainContext do bytes.filterMapM fun b => return (← getBitVecValue? b).map (·.2.toNat)
      if values.length == bytes.length && values.length ≤ 8 then
        -- The byte is one of the new text, as a number, or one of the string.
        let values := values.eraseDups
        let numbers ← withMainContext do withLocalDeclD `n (mkConst ``Nat) fun n => do
          let each ← values.mapM fun v => mkEq n (toExpr v)
          mkLambdaFVars #[n] (match each.reverse with | [] => mkConst ``False | last :: rest => rest.foldl (fun p q => mkOr q p) last)
        bytesOf e fun i => learn do
          let source := mkAppN (mkConst ``replace_from) #[c, new, numbers]
          let all ← mkDecideProof (← Core.betaReduce (← inferType source).bindingDomain!)
          let proof := mkAppN source #[all, s, i]
          mkExpectedTypeHint proof (← Core.betaReduce (← inferType proof))
    let absent (t : Expr) : MetaM Expr := return mkNot (← mkAppM ``Membership.mem #[t, c])
    if ← tryLearn (absent new) `(tactic| byte_missing) then
      let some clean := (← withMainContext getLCtx).lastDecl | continue
      learn (return mkApp4 (mkConst ``replace_free) c new clean.toExpr s)
      bytesOf e fun i => learn (return mkAppN (mkConst ``replace_at) #[c, new, clean.toExpr, s, i])
  unless found do throwError "no result"

/-- Prove that an int can hold the size of the result. -/
elab "replace_fits" : tactic => do
  let (``Fits, #[new, s]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "another goal"
  let fixed := (← instantiateMVars new).listLit?.isSome
  try
    evalTactic (← `(tactic| (
    refine ⟨?_, ?_, ?_⟩
    · omega
    · (try simp only [List.length_cons, List.length_nil]); omega
    · refine .inl ?_; (try simp only [List.length_cons, List.length_nil]); omega)))
    return
  catch _ => pure ()
  if fixed then
    evalTactic (← `(tactic| (
      (try library_facts)
      refine ⟨?_, ?_, .inr ?_⟩ <;> (try simp only [List.length_cons, List.length_nil, List.length_append, List.length_take, List.length_drop]) <;> omega)))
  else
    let numbers := (← allTerms).filterMap number? |>.filter fun n => 0 ≤ n && n < 4611686018427387904
    let numbers := (numbers.foldl (fun ns n => if ns.contains n then ns else ns.push n) #[]).qsort (· < ·)
    let size (e : Expr) : TacticM Expr := withMainContext do mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[e]]
    let (some a, some b) := (← bound? true (← size s) numbers, ← bound? true (← size new) numbers) | throwError "no limit"
    let (a, b) ← withMainContext do return (← Term.exprToSyntax a, ← Term.exprToSyntax b)
    evalTactic (← `(tactic| exact fits_few $a $b (by decide)))

/-- Prove a goal about what is in a result, or that nothing was replaced. -/
macro "replace_rule" : tactic => `(tactic| first
  | (refine replace_missing _ _ _ ?_; byte_missing)
  | (refine Eq.symm (replace_missing _ _ _ ?_); byte_missing)
  | (found_bytes
     simp only [mem_replace] at *
     first
     | done
     | decide
     | (simp_all; done)
     | grind)
  | (found_bytes; byte_missing))

/-! ### Finding the function in a generated model -/

/-- Commands that show that the function `n` in a model is strings.Replace
without a limit, for an old text of one byte. -/
def links (n : Name) : Command.CommandElabM (Array Syntax) := do
  let env ← getEnv
  let value (n : Name) : Option Expr := do (← env.find? n).value?
  let some step := value (n ++ `step) | return #[]
  let some count := value (n ++ `Callee0 ++ `implementation) | return #[]
  let some start := value (n ++ `entry) | return #[]
  let some counted := count.find? (·.isAppOfArity `Vergo.countByte 2) | return #[]
  let some next := step.find? (·.isAppOfArity (n ++ `Step.next) 4) | return #[]
  let some grows := start.find? fun e => e.isAppOfArity ``HMul.hMul 6 && !(number? (e.getArg! 4)).isSome | return #[]
  let new := (next.getArg! 0).appArg!
  let k := grows.appArg!
  let some c := counted.appArg!.nat? | return #[]
  let c := Syntax.mkNumLit (toString c)
  let #[impl, entry, run, step, next, done, panic, written] := idents n
    #["implementation", "entry", "run", "step", "Step.next", "Step.done", "Step.panic", "written"] | return #[]
  let #[count, find] := idents n #["Callee0.implementation", "Callee1.implementation"] | return #[]
  let counts ← `(show ($count s : Int) = ((s.count $c : Nat) : Int) from rfl)
  -- From Go 1.27 on, IndexByte first compares the string with the byte.
  let finds ← `(fun t => by
    first
    | (have e : $find t = RuleSplit.index t $c := RuleSplit.index_self t $c; exact e)
    | (have e : $find t = RuleSplit.index t $c := rfl; exact e))
  if new.hasLooseBVars then
    return #[← `(command|
      theorem $written (s new : Text) (h : Fits new s) (f : Nat) (hf : s.length ≤ f) : $impl s new f = $done (replace $c new s) := by
        by_cases same : [$c] = new
        · subst same
          rw [replace_same]
          rw [$impl:ident, show $entry s [$c] = $done s from if_pos rfl]
        have e : $entry s new = goStart $next $done $panic (s.count $c : Nat) (BitVec.ofInt 64 ((new.length : Int) - 1)).toInt s := if_neg same
        refine replaces $next $done $panic (c := $c) $finds (run := $run s new) h.1 ?_ ?_ (wrap _ (by have := h.2.1; omega)) h ($impl s new) ?_ ?_ f hf
        · intro f s0 s1 s2 s3 t0 t1 t2 t3 h
          have h : $step s new s0 s1 s2 s3 = _ := h
          rw [$run:ident, h]
        · intro f s0 s1 s2 s3 r h
          have h : $step s new s0 s1 s2 s3 = _ := h
          rw [$run:ident, h]
        · intro f r h
          rw [$impl:ident, e, h]
        · intro f t0 t1 t2 t3 h
          rw [$impl:ident, e, h])]
  let some k := number? k | return #[]
  let some (_, new) := new.listLit? | return #[]
  let new ← new.toArray.mapM fun b => do
    let some b := b.nat? | throwError "not a constant"
    return Syntax.mkNumLit (toString b)
  let new ← `(([$new,*] : Text))
  let k ← if k < 0 then `((-1 : Int)) else `(($(Syntax.mkNumLit (toString k)) : Int))
  return #[← `(command|
    theorem $written (s : Text) (h : Fits $new s) (f : Nat) (hf : s.length ≤ f) : $impl s f = $done (replace $c $new s) := by
      have e : $entry s = goStart $next $done $panic (s.count $c : Nat) $k s := by
        have e := $counts
        unfold $entry goStart
        rw [e]
      refine replaces $next $done $panic (c := $c) (new := $new) $finds (run := $run s) h.1 ?_ ?_ (k := $k) (by decide) h ($impl s) ?_ ?_ f hf
      · intro f s0 s1 s2 s3 t0 t1 t2 t3 h
        have h : $step s s0 s1 s2 s3 = _ := h
        rw [$run:ident, h]
      · intro f s0 s1 s2 s3 r h
        have h : $step s s0 s1 s2 s3 = _ := h
        rw [$run:ident, h]
      · intro f r h
        rw [$impl:ident, e, h]
      · intro f t0 t1 t2 t3 h
        rw [$impl:ident, e, h])]

elab "link_replace " n:ident : command => do linkFunction (← links n.getId)

end RuleReplace
