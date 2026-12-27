import RuleLoop

/- Automatic proofs about functions that call themselves and loops over linked
   lists and trees.

   Such a function is replaced by a function `value` without fuel. For each one
   this module proves three theorems in the model's own namespace:
   `written` says that the model returns `value` for every input in a domain,
   `unfold` says what one call does, with `value` in place of the self calls, and
   `facts` says what is always true of the result.
   A loop over a list is such a function too: a pass calls the loop with the next
   values of the loop variables. The facts are guessed, as rule_loop.lean does. -/
namespace RuleRecursion
open Lean Meta Elab Tactic RuleArithmetic RuleLoop

/-! ### What a proof consists of -/

/-- Something with the property `P`, if there is one. -/
noncomputable def pick {α : Type} (some : Nonempty α) (P : α → Prop) : α := @Classical.epsilon α some P

theorem pick_spec {α : Type} (some : Nonempty α) {P : α → Prop} {x : α} (h : P x) : P (pick some P) :=
  @Classical.epsilon_spec α P ⟨x, h⟩

theorem later {α : Type} {run : Nat → α} {x : α} (h : Ends run x) : Ends (fun f => run (f + 1)) x :=
  h.elim fun n hn => ⟨n, fun f hf => hn (f + 1) (Nat.le_succ_of_le hf)⟩

theorem sooner {α : Type} {run : Nat → α} {x : α} (h : Ends (fun f => run (f + 1)) x) : Ends run x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact hn g (by omega)

/-- An amount of fuel that is enough. -/
noncomputable def Ends.least {α : Type} {run : Nat → α} {x : α} (h : Ends run x) : Nat := Classical.choose h

theorem Ends.after {α : Type} {run : Nat → α} {x : α} (h : Ends run x) : ∀ f, Ends.least h ≤ f → run f = x := Classical.choose_spec h

/-- With enough fuel for the passes and for the calls in them, a loop returns `x`.
Its result does not depend on `u`, the inputs that it never uses. -/
def Done {U α : Type} (run : U → Nat → Nat → α) (x : α) : Prop := ∀ u, ∃ n, ∀ b k, n ≤ b → n ≤ k → run u b k = x

theorem Done.ends {U α : Type} {run : U → Nat → Nat → α} {x : α} (h : Done run x) (u : U) : Ends (fun f => run u f f) x :=
  (h u).elim fun n hn => ⟨n, fun f hf => hn f f hf hf⟩

theorem Done.unique {U α : Type} (any : Nonempty U) {run : U → Nat → Nat → α} {x y : α} (h : Done run x) (k : Done run y) : x = y :=
  any.elim fun u => (h.ends u).unique (k.ends u)

theorem Done.last {U α : Type} {run : U → Nat → Nat → α} {step : Nat → α} {x : α} (h : Ends step x)
    (same : ∀ u b k, step b = x → run u b (k + 1) = x) : Done run x := by
  obtain ⟨n, hn⟩ := h
  refine fun u => ⟨n + 1, fun b k hb hk => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  exact same u b g (hn b (by omega))

theorem Done.next {U α : Type} {run after : U → Nat → Nat → α} {step : Nat → α} {s x : α} (h : Ends step s)
    (same : ∀ u b k, step b = s → run u b (k + 1) = after u b k) (rest : Done after x) : Done run x := by
  obtain ⟨n, hn⟩ := h
  intro u
  obtain ⟨m, hm⟩ := rest u
  refine ⟨max n m + 1, fun b k hb hk => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [same u b g (hn b (by omega))]
  exact hm b g (by omega) (by omega)

theorem induct {A : Type} (m : A → Nat) (Q : A → Prop) (step : ∀ a, (∀ b, m b < m a → Q b) → Q a) (a : A) : Q a := by
  suffices ∀ k a, m a < k → Q a from this _ a (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih => exact fun a h => step a fun b hb => ih b (by omega)

/-- What is known of the result `x`: the model gives it, it is `y`, and `P`. -/
structure Known {R : Type} (E : R → Prop) (P : R → Prop) (x y : R) : Prop where
  ends : E x
  same : x = y
  facts : P x

theorem Known.leaf {R : Type} {some : Nonempty R} {E P : R → Prop} {y : R} (unique : ∀ x y, E x → E y → x = y) (h : E y) (p : P y) :
    Known E P (pick some E) y := by
  have e := pick_spec some h
  have same := unique _ _ e h
  exact ⟨e, same, same.symm ▸ p⟩

/-- The remainder in Go has the sign of `x` and is smaller than `y`. -/
theorem tmod_size (x y : Int) : (1 ≤ y → -y < x.tmod y ∧ x.tmod y < y) ∧ (y ≤ -1 → y < x.tmod y ∧ x.tmod y < -y) ∧
    (0 ≤ x → 0 ≤ x.tmod y ∧ x.tmod y ≤ x) ∧ (x ≤ 0 → x ≤ x.tmod y ∧ x.tmod y ≤ 0) := by
  have pos : ∀ x y : Int, 0 ≤ x → 1 ≤ y → 0 ≤ x.tmod y ∧ x.tmod y < y ∧ x.tmod y ≤ x := fun x y hx hy => by
    have := Int.tmod_add_tdiv x y
    have := Int.mul_nonneg (show 0 ≤ y by omega) (Int.tdiv_nonneg hx (show 0 ≤ y by omega))
    exact ⟨Int.tmod_nonneg y hx, Int.tmod_lt_of_pos x (by omega), by omega⟩
  by_cases hy : y = 0
  · subst hy; simp
  · by_cases hx : 0 ≤ x <;> by_cases h : 0 ≤ y
    · have := pos x y hx (by omega); omega
    · have := pos x (-y) hx (by omega); rw [Int.tmod_neg] at this; omega
    · have := pos (-x) y (by omega) (by omega); rw [Int.neg_tmod] at this; omega
    · have := pos (-x) (-y) (by omega) (by omega); rw [Int.tmod_neg, Int.neg_tmod] at this; omega

/-! ### Linked types -/

/-- The name of a linked type, which is a pointer to a struct that has such pointers. -/
def linked? (t : Expr) : MetaM (Option Name) := do
  let .const n _ := t.consumeMData | return none
  return if n.getPrefix == `GoRecords && (← getEnv).contains (n ++ `nodes) && (← getEnv).contains (n ++ `node) then some n else none

def linkedType? (e : Expr) : MetaM (Option Name) := do linked? (← whnfR (← inferType e))

/-- The number of nodes as an integer, in the form that tactics use. -/
def nodeCount (n : Name) (e : Expr) : MetaM Expr := castInt (mkApp (mkConst (n ++ `nodes)) e)

/-- The linked types of the model. -/
def linkedTypes : MetaM (Array Name) := do
  let some i := (← getEnv).getModuleIdx? `Model | return #[]
  return (← getEnv).header.moduleData[i.toNat]!.constNames.filterMap fun n =>
    if lastName n == "nodes" && n.getPrefix.getPrefix == `GoRecords then some n.getPrefix else none

/-- The equations of the definitions about linked types: for null and for a node. -/
def linkedRules : MetaM (Array Ident) := do
  return (← linkedTypes).flatMap fun n =>
    #[`f_NonNil, `f_Value, `nodes, `Valid].flatMap (fun f => #[f ++ `eq_1, f ++ `eq_2]) ++ #[`of, `node.injEq] |>.map (mkIdent <| `_root_ ++ n ++ ·)

/-- What `xs[1:]` stands for ends where `xs` ends. -/
theorem take_all {α : Type} (l : List α) : l.take (Int.toNat (l.length : Int)) = l := by simp

/-- Int.toNat_natCast is true by definition. Lean's kernel then calculates with
the number, which is too deep for one like 2^64. -/
theorem toNat_cast (n : Nat) : Int.toNat (n : Int) = n := by omega

/-- Follow the definitions about linked types for known nodes, and those about slices. -/
elab "linked_simp" : tactic => do
  -- A model without linked types has no such rules, and the list must not start with a comma.
  let rules ← (#[mkIdent ``ne_eq] ++ (← linkedRules)).mapM fun r => `(Lean.Parser.Tactic.simpLemma| $r:ident)
  evalTactic (← `(tactic| simp only [$rules,*, reduceCtorEq, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true,
    not_true_eq_false, not_false_eq_true, ↓reduceIte, true_and, and_true, Bool.not_eq_true', Bool.not_eq_false, eq_self,
    decide_true, decide_false, false_implies, true_implies, implies_true, false_and, and_false, false_or, or_false, true_or, or_true,
    List.length_nil, List.length_cons, List.length_append, List.not_mem_nil, List.forall_mem_cons, ↓take_all, List.length_drop, List.length_take, toNat_cast,
    Int.reduceToNat, Int.cast_ofNat_Int, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.one_mul, BitVec.mul_one, BitVec.zero_mul, BitVec.mul_zero, BitVec.reduceEq, BitVec.reduceDiv, BitVec.reduceMod] at *))

/-- Look at both cases of each pointer that the code looks at. -/
elab "open_linked" : tactic => do
  let rec go : Nat → TacticM Unit
    | 0 => return
    | n + 1 => do
      evalTactic (← `(tactic| try linked_simp))
      let some g := (← getUnsolvedGoals).head? | return
      let x? ← g.withContext do
        for e in ← allTerms do
          let .const f _ := e.getAppFn | continue
          unless f.getPrefix.getPrefix == `GoRecords && e.getAppNumArgs == 1 do continue
          unless lastName f matches "f_NonNil" | "f_Value" do continue
          let some t ← linkedType? e.appArg! | continue
          -- What is left of a known node is in a place where nothing can be replaced.
          if e.appArg!.isAppOf (t ++ `node) || e.appArg!.isConstOf (t ++ `null) then continue
          return some e.appArg!
        return none
      let some x := x? | return
      if x.isFVar then
        let subgoals ← g.cases x.fvarId!
        let mut left := []
        for s in subgoals do
          setGoals [s.mvarId]
          go n
          left := left ++ (← getUnsolvedGoals)
        setGoals left
      else
        let id ← g.withContext <| Term.exprToSyntax x
        evalTactic (← `(tactic| rcases same : $id:term))
        let mut left := []
        for s in ← getUnsolvedGoals do
          setGoals [s]
          evalTactic (← `(tactic| try simp only [same] at *))
          go n
          left := left ++ (← getUnsolvedGoals)
        setGoals left
  go 6

/-! ### Functions that are known -/

def known? (ns : Name) : MetaM Bool := return (← getEnv).contains (ns ++ `facts)

/-- The calls of known functions among the terms: the namespace and the arguments. -/
def valueCall? (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let .const n _ := e.getAppFn | return none
  unless lastName n == "value" && (← known? n.getPrefix) do return none
  let arity ← forallTelescope (← inferType (mkConst (n.getPrefix ++ `ends))) fun xs _ => return xs.size - 1
  return if e.getAppNumArgs == arity then some (n.getPrefix, e.getAppArgs) else none

/-- The calls of known functions in `e`. -/
def valueCalls (e : Expr) : MetaM (Array Expr) := (argsFirst e #[]).filterM fun e => return (← valueCall? e).isSome

/-- Prove that an input is in the domain of a function. -/
macro "in_domain" : tactic => `(tactic| (
  (try linked_simp) <;> (repeat' apply And.intro) <;> first | known | linear | (wrapped_facts; linear)))

/-- The conjuncts of the proof `h` of `p`. -/
partial def parts (h p : Expr) : Array (Expr × Expr) :=
  match p.getAppFnArgs with
  | (``And, #[a, b]) => parts (mkApp3 (mkConst ``And.left) a b h) a ++ parts (mkApp3 (mkConst ``And.right) a b h) b
  | _ => if p.isConstOf ``True then #[] else #[(h, p)]

/-- Add what is known of the results of functions. -/
def learnResults (lemm : Name) (ok : Name → Array Expr → MetaM Bool) (seen : IO.Ref (Std.HashSet Expr)) : TacticM Bool := do
  let mut found := false
  for _ in [0:40] do
    let some g := (← getUnsolvedGoals).head? | return found
    let some (e, ns, args) ← g.withContext do
      for e in ← allTerms do
        if (← seen.get).contains e then continue
        if let some (ns, args) ← valueCall? e then if ← ok ns args then return some (e, ns, args)
      return none
      | return found
    seen.modify (·.insert e)
    let h := mkAppN (mkConst (ns ++ lemm)) args
    let proof? ← limited 20000 (otherwise := none) <| withMainContext do
      let .forallE _ dom _ _ ← whnfR (← inferType h) | throwError "no domain"
      return some (mkApp h (← proveBy dom `(tactic| in_domain)))
    let some proof := proof? | continue
    found := true
    withMainContext do
      for (h, _) in parts proof (← instantiateMVars (← inferType proof)) do learn (return h)
  return found

/-- `p` under the condition `c`. Linear arithmetic does not look into this. -/
def Under (c p : Prop) : Prop := c → p

def underCondition? (d : LocalDecl) : MetaM (Option (Expr × Expr)) := do
  if d.isImplementationDetail then return none
  let (``Under, #[c, p]) := (← instantiateMVars d.type).getAppFnArgs | return none
  return some (c, p)

/-- Keep linear arithmetic from trying the conditions of facts in all combinations. -/
elab "hide_conditions" : tactic => do
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let .forallE _ c p _ ← instantiateMVars d.type | continue
    if p.hasLooseBVars then continue
    let facts ← withMainContext do return (← isProp c) && (← isProp p)
    unless facts do continue
    learn (mkExpectedTypeHint d.toExpr (mkApp2 (mkConst ``Under) c p))
    replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]

/-- Settle conditions of the facts, with a case for each one that is not known. -/
partial def useConditions (splits : Nat) : TacticM Unit := do
  let mut known : Array (Expr × Expr) := #[]
  let mut open? : Option Expr := none
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    let some (c, _) ← withMainContext <| underCondition? d | continue
    let mut proofs := #[]
    let mut holds := true
    let mut never := false
    for a in conjuncts c do
      if let some (_, h) := known.find? (·.1 == a) then proofs := proofs.push h
      else if known.any (·.1 == mkNot a) then never := true; break
      else if let some h ← linear? a then
        known := known.push (a, h)
        proofs := proofs.push h
      else if let some h ← linear? (mkNot a) then
        known := known.push (mkNot a, h)
        never := true
        break
      else
        holds := false
        if open?.isNone then open? := some a
        break
    if never then replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
    else if holds then
      learn do
        let rec build : Expr → List Expr → MetaM (Expr × List Expr)
          | e, hs => do
            if let (``And, #[a, b]) := e.getAppFnArgs then
              let (x, hs) ← build a hs
              let (y, hs) ← build b hs
              return (mkApp4 (mkConst ``And.intro) a b x y, hs)
            let h :: hs := hs | throwError "no proof"
            return (h, hs)
        let (h, _) ← build c proofs.toList
        return mkApp d.toExpr h
      replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
  let some a := open? | return
  if splits == 0 then
    for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
      if (← withMainContext <| underCondition? d).isSome then replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
    return
  let c ← withMainContext <| Term.exprToSyntax a
  evalTactic (← `(tactic| by_cases case : $c))
  let mut left := []
  for g in ← getUnsolvedGoals do
    setGoals [g]
    useConditions (splits - 1)
    left := left ++ (← getUnsolvedGoals)
  setGoals left

elab "use_conditions" : tactic => do
  evalTactic (← `(tactic| hide_conditions))
  useConditions 4

/-- Say how large remainders are, and forget what they are. -/
elab "remainders" : tactic => do
  let mut seen : Array Expr := #[]
  for e in ← allTerms do
    if e.isAppOfArity ``Int.tmod 2 && !seen.contains e then
      seen := seen.push e
      learn (return mkApp2 (mkConst ``tmod_size) (e.getArg! 0) (e.getArg! 1))
      -- That is enough, unless there is a quotient of the same numbers.
      let quotient := mkApp2 (mkConst ``Int.tdiv) (e.getArg! 0) (e.getArg! 1)
      if (← allTerms).contains quotient then continue
      let g ← getMainGoal
      replaceMainGoal [← g.withContext do
        let facts ← (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
          if d.isImplementationDetail then return false else isProp d.type
        return (← g.generalizeHyp #[{ expr := e, xName? := some `rest }] (facts.map (·.fvarId))).2.2]

elab "function_facts" : tactic => do
  let seen ← IO.mkRef {}
  unless ← learnResults `facts (fun _ _ => return true) seen do throwError "no function"

/-- Take facts apart that say several things. -/
elab "split_facts" : tactic => do
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let ps := parts d.toExpr (← instantiateMVars d.type)
    if ps.size == 1 then continue
    withMainContext do for (h, _) in ps do learn (return h)
    replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]

/-- Write unsigned numbers as natural numbers. -/
elab "unsigned_facts" : tactic => do
  unless (← allTerms).any fun e => (e.isAppOf ``LT.lt || e.isAppOf ``LE.le || e.isAppOf ``Eq || e.isAppOf ``BitVec.toNat) && (e.find? (·.isAppOf ``BitVec.toNat)).isSome
    || e.isAppOf ``Eq && (e.getArg! 0).isAppOf ``BitVec do throwError "no unsigned numbers"
  evalTactic (← `(tactic| simp only [bitvec_to_nat, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, ne_eq,
    BitVec.toNat_and, Nat.and_one_is_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at *))

macro "recursion_start" : tactic => `(tactic| (
  (try remainders)
  (try unsigned_facts)
  open_linked <;> split_facts <;> hide_conditions <;> (try (exfalso; linear)) <;> (try function_facts) <;> (try open_linked) <;> split_facts <;>
  use_conditions <;> split_facts <;> (try add_facts)))

macro "recursion_close" : tactic => `(tactic| first
  | known
  | linear
  | (simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *; linear))

/-- Fails if the goal is no implication. -/
elab "some_condition" : tactic => do
  unless (← instantiateMVars (← getMainTarget)).isForall do throwError "no condition"

macro "recursion_last" : tactic => `(tactic| first
  | (some_condition; intros; split_facts; (repeat' apply And.intro) <;> recursion_close)
  | ((repeat' apply And.intro) <;> recursion_close))

/-! ### Reading a function -/

/-- What a function does with an input. Before `rest` it calls itself with `args`. -/
inductive Tree where
  | branch (cond dec : Expr) (yes no : Tree)
  | own (args : Array Expr) (rest : Tree)
  /-- A pass of a loop goes on, so the result is that of the next pass. -/
  | next (args results : Array Expr)
  | leaf (results : Array Expr)
  | bad
  deriving Inhabited

structure Function where
  /-- Where its theorems are. -/
  ns : Name
  value : Name
  types : Array Expr
  results : Array Expr
  /-- The constructor for a result. -/
  done : Name
  /-- What it does with some arguments and the fuel `f`. -/
  body : Array Expr → Expr → Expr
  /-- `Ends`, or `Done` for a loop, that says that the arguments give a result. -/
  ends : Array Expr → Expr → MetaM Expr
  /-- For a loop, how many inputs come before the loop variables, and the types of
  the inputs that it never uses. -/
  loop : Option (Nat × Expr) := none
  /-- A pass of the loop as the model writes it, from the arguments, the unused inputs and the fuel. -/
  pass : Array Expr → Expr → Expr → MetaM Expr := fun _ _ _ => throwError "no loop"
  deriving Inhabited

/-- Whether to replace a definition by what it stands for. -/
def opensHere (n : Name) : MetaM Bool := do
  if lastName n == "of" && n.getPrefix.getPrefix == `GoRecords then return true
  opens n

def openTerm (e : Expr) : MetaM Expr := do openParts (← openAll e opensHere)

def Function.valueAt (fn : Function) (args : Array Expr) : Expr := mkAppN (mkConst fn.value) args

/-- `done` with the parts of the tuple `x`. -/
def doneOf (done : Name) (count : Nat) (x : Expr) : MetaM Expr := return mkAppN (mkConst done) (← fields count x)

/-- What the arguments of a generated `step` or `run` are. `budget` is the fuel for the calls in a pass. -/
inductive Slot where
  | used | unused | budget | count
  deriving BEq, Inhabited

def slots (step : Name) (run : Bool) : MetaM (Array Slot) := do
  let some (.defnInfo d) := (← getEnv).find? step | throwError "no loop"
  let states := (← ctorTypes (step.getPrefix ++ `Step.next)).size
  lambdaTelescope d.value fun xs body => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      if run && i + states == xs.size then out := out.push .count
      let x := xs[i]
      if (← x.fvarId!.getUserName).eraseMacroScopes == `budget then out := out.push .budget
      else out := out.push (if i + states < xs.size && !body.containsFVar x.fvarId! then .unused else .used)
    return out

/-- The arguments of a call of a generated `run` that matter, and the others without the fuel. -/
def runArgs (run : Name) (args : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let all := (← slots (run.getPrefix ++ `step) true).zip args
  let pick (s : Slot) := all.filterMap fun (t, a) => if s == t then some a else none
  return (pick .used, pick .unused)

/-- A call whose result is needed: the function, if it is not `fn` itself, the arguments and what the model returns. -/
structure Stuck where
  other : Option Name
  args : Array Expr
  gives : Expr
  /-- The inputs that a loop never uses. -/
  unused : Array Expr := #[]

def Function.stuck? (fn : Function) (s : Expr) : MetaM (Option Stuck) := do
  let .const n _ := s.getAppFn | return none
  let ns := n.getPrefix
  if lastName n == "runRec" then
    let args ← s.getAppArgs[1:].toArray.mapM (openTerm ·)
    if ns == fn.ns then return some ⟨none, args, ← doneOf fn.done fn.results.size (fn.valueAt args), #[]⟩
  let (ns, args, unused) ← match lastName n with
    | "run" => unless (← getEnv).contains (ns ++ `loop ++ `ends) do return none
               pure (ns ++ `loop, ← runArgs n s.getAppArgs)
    | "implementation" => pure (ns, s.getAppArgs.pop, #[])
    | _ => return none
  unless (← getEnv).contains (ns ++ `ends) do return none
  let args ← args.mapM (openTerm ·)
  let gives ← forallTelescope (← inferType (mkConst (ns ++ `ends))) fun xs e => return e.appArg!.replaceFVars xs[:args.size].toArray args
  return some ⟨some ns, args, gives, unused⟩

/-- Follow the code as far as the results of its calls are not needed. -/
def next (e : Expr) : MetaM (Expr × Option Expr) := do RuleLoop.reduce (← openParts (← RuleLoop.reduce e).1)

partial def Function.read (fn : Function) (inputs : Array Expr) (e : Expr) : MetaM Tree := do
  let (e, stuck) ← next e
  match stuck with
  | none =>
    if isOutcome e "done" then return .leaf (← e.getAppArgs.mapM (openTerm ·))
    if let some (k, _) := fn.loop then
      if isOutcome e "next" then
        let args := inputs[:k].toArray ++ (← e.getAppArgs.mapM (openTerm ·))
        return .next args (← fields fn.results.size (fn.valueAt args))
    return .bad
  | some s =>
    if let (``ite, #[_, c, dec, a, b]) := s.getAppFnArgs then
      return .branch (← openTerm c) (← openTerm dec) (← fn.read inputs (put e s a)) (← fn.read inputs (put e s b))
    let some call ← fn.stuck? s | throwError "cannot follow {s}"
    let rest ← fn.read inputs (put e s call.gives)
    if call.other.isNone then return .own call.args rest else return rest

/-- Whether every way through ends in a panic. -/
partial def Tree.panics : Tree → Bool
  | .branch _ _ yes no => yes.panics && no.panics
  | .own _ rest => rest.panics
  | .next .. | .leaf _ => false
  | .bad => true

/-- The result of a function of type `R`. It never panics, so a condition that
only prevents a panic is left out. A function that always panics gives `other`. -/
partial def Tree.term (R other : Expr) (t : Tree) : MetaM Expr := do
  if t.panics then return other
  match t with
  | .branch c dec yes no =>
    if yes.panics then no.term R other
    else if no.panics then yes.term R other
    else return mkAppN (mkConst ``ite [1]) #[R, c, dec, ← yes.term R other, ← no.term R other]
  | .own _ rest => rest.term R other
  | .next _ xs | .leaf xs => tuple xs
  | .bad => return other

/-- One step on the way through a function: a condition, or a self call. -/
inductive Step where
  | cond (c : Expr)
  | own (args : Array Expr)
  deriving Inhabited, BEq

/-- Every way through a function, with the results, or none if it panics there. -/
partial def Tree.routes (t : Tree) (steps : Array Step := #[]) : Array (Array Step × Option (Array Expr)) :=
  match t with
  | .branch c _ yes no => yes.routes (steps.push (.cond c)) ++ no.routes (steps.push (.cond (mkNot c)))
  | .own args rest => rest.routes (steps.push (.own args))
  | .next args xs => #[(steps.push (.own args), some xs)]
  | .leaf xs => #[(steps, some xs)]
  | .bad => #[(steps, none)]

/-! ### Searching for facts -/

/-- Which of `goals` follow from `hyps` for all values of `vars`. -/
def followFrom (vars hyps goals : Array Expr) : TacticM (Array Bool) := do
  if goals.isEmpty then return #[]
  let tags := goals.mapIdx fun i g => mkApp2 (mkConst ``Goal) (toExpr i) g
  let all ← mkForallFVars vars (← (hyps ++ tags).foldrM (mkArrow · ·) (mkConst ``False))
  let start ← Tactic.saveState
  let result ← limited 400000 (otherwise := goals.map fun _ => false) do
    let mut ok := goals.map fun _ => true
    let m ← mkFreshExprSyntheticOpaqueMVar all
    for g in ← Tactic.run m.mvarId! (evalTactic (← `(tactic| (intros; recursion_start)))) do
      let mut g := g
      let mut left := #[]
      for d in (← g.getDecl).lctx do
        if let (``Goal, #[i, p]) := (← instantiateMVars d.type).getAppFnArgs then
          let some i := i.nat? | throwError "no goal number"
          left := left.push (i, p)
          g ← g.tryClear d.fvarId
      for (i, p) in left do
        if ok[i]! then
          ok := ok.set! i (← g.withContext do closes p (← `(tactic| recursion_last)) 20000)
    return ok
  start.restore
  return result

/-- A proof of `goal` from `hyps`, each with its proof. -/
def proveFrom (vars : Array Expr) (hyps : Array (Expr × Expr)) (goal : Expr) : TacticM Expr := do
  if goal.isConstOf ``True then return mkConst ``True.intro
  let all ← mkForallFVars vars (← (hyps.map (·.1)).foldrM (mkArrow · ·) goal)
  let proof ← withLCtx {} {} <| proveBy all `(tactic| (intros; recursion_start <;> (repeat' apply And.intro) <;> recursion_last))
  return mkAppN proof (vars ++ hyps.map (·.2))

/-- What the search knows about a function. All are functions of the arguments,
the facts also of the result. -/
structure Guess where
  domain : Array Expr
  facts : Array Expr
  measure : Expr
  deriving Inhabited

/-- One more than the largest int, unless the model calculates with larger integers. -/
def intLimit : MetaM Int := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? `indexLimit | return 2 ^ 63
  let some n := number? d.value | return 2 ^ 63
  let some i := env.getModuleIdx? `Model | return n
  let wide := env.header.moduleData[i.toNat]!.constants.any fun c => c.value?.any fun v =>
    (v.find? fun e => e.isAppOfArity ``BitVec.ofInt 2 && (e.getArg! 0).nat? == some 64).isSome
  return if wide then 2 ^ 63 else n

def integerRange (x : Expr) : MetaM (Array Expr) := do
  let n ← intLimit
  return #[← mkAppM ``LE.le #[toExpr (-n), x], ← mkAppM ``LE.le #[x, toExpr (n - 1)]]

/-- What the Go types of values say. -/
def fromTypes (xs : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for x in ← xs.flatMapM leaves do
    let t ← whnfR (← inferType x)
    if t.isConstOf ``Int then out := out ++ (← integerRange x)
    if let some n ← linked? t then out := out.push (mkApp (mkConst (n ++ `Valid)) x)
    if t.isAppOf ``List then out := out.push (← mkAppM ``LE.le #[← toInteger (← mkAppM ``List.length #[x]), toExpr (9223372036854775807 : Int)])
  return out

/-- How many bits the code gives to the number `e`, if it is calculated for a type smaller than int. -/
def bitsOf? (e : Expr) : MetaM (Option Nat) := do
  let (``BitVec.toInt, #[w, _]) := e.getAppFnArgs | return none
  let some w := w.nat? | return none
  return if 0 < w && (2 : Int) ^ (w - 1) < (← intLimit) then some w else none

def smallRange (bits : Nat) (x : Expr) : MetaM (Array Expr) := do
  let n : Int := 2 ^ (bits - 1)
  return #[← mkAppM ``LE.le #[toExpr (-n), x], ← mkAppM ``LE.le #[x, toExpr (n - 1)]]

/-- What the self calls say about the types of the arguments. The model has Int for each signed type. -/
def fromCalls (args : Array Expr) (calls : Array (Array Expr)) : MetaM (Array Expr) := do
  let mut out := #[]
  for h : i in [0:args.size] do
    let given := (calls.map (·[i]!)).filter (· != args[i])
    let bits ← given.mapM bitsOf?
    let some (some w) := bits[0]? | continue
    if bits.all (· == some w) then out := out ++ (← smallRange w args[i])
  return out

/-- The size of a value: a number, or how many elements or nodes it has. -/
def sizeOf? (x : Expr) : MetaM (Option Expr) := do
  if let some n ← linkedType? x then return some (← nodeCount n x)
  match ← size? x with
  | some s => return some (← asInt s)
  | none => return none

def le (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def add (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
def int (n : Int) : Expr := toExpr n

/-- The integers and the sizes among the arguments. -/
structure Sizes where
  ints : Array Expr
  nodes : Array Expr
  others : Array Expr

def Sizes.of (args : Array Expr) : MetaM Sizes := do
  let mut out : Sizes := ⟨#[], #[], #[]⟩
  for x in ← args.flatMapM leaves do
    let some s ← sizeOf? x | continue
    if (← linkedType? x).isSome then out := { out with nodes := out.nodes.push s }
    else if (← whnfR (← inferType x)).isConstOf ``Int then out := { out with ints := out.ints.push s }
    else out := { out with others := out.others.push s }
  return out

def Sizes.sum (s : Sizes) : MetaM (Option Expr) := do
  if s.nodes.isEmpty then return none
  return some (← s.nodes[1:].toArray.foldlM add s.nodes[0]!)

/-- More nodes than any input has, but so few that arithmetic with them does not wrap around. -/
def manyNodes : MetaM Int := do
  return (← intLimit) / 2

/-- Conditions under which more may be true of a result: numbers that are not negative. -/
def guards (args ints : Array Expr) : MetaM (Array Expr) := do
  let s ← Sizes.of args
  let mut out := #[]
  for x in ints do out := out.push (← le (int 0) x)
  if let some sum ← s.sum then
    for x in ints do out := out.push (← mkAppM ``LT.lt #[← add x sum, int (← manyNodes)])
  return out

/-- Guesses about the results `rs`. -/
def guesses (args rs : Array Expr) (constants : Array Int) : MetaM (Array Expr) := do
  let s ← Sizes.of args
  let mut against := #[int 0, int 1] ++ s.ints ++ s.others
  if let some sum ← s.sum then
    against := against ++ #[sum, ← add sum (int 1)]
    if s.nodes.size > 1 then against := against ++ s.nodes
    for x in s.ints ++ s.others do against := against.push (← add x sum)
  for c in constants do unless c == 0 || c == 1 do against := against.push (int c)
  let mut out := #[]
  for r in ← rs.flatMapM leaves do
    if (← whnfR (← inferType r)).isConstOf ``Bool then
      out := out ++ #[← mkEq r (mkConst ``Bool.true), ← mkEq r (mkConst ``Bool.false)]
      if let some sum ← s.sum then out := out.push (← mkArrow (← mkEq r (mkConst ``Bool.true)) (← le (int 1) sum))
    let some r ← sizeOf? r | continue
    for x in against do out := out ++ #[← le r x, ← le x r]
    -- A remainder or an index is less than another number.
    for x in s.ints ++ s.others do out := out.push (← le (← add r (int 1)) x)
  return out

/-- The numbers with which the rule compares something. -/
def ruleConstants : MetaM (Array Int) := do
  let some (.defnInfo d) := (← getEnv).find? `implementation | return #[]
  let found ← IO.mkRef #[]
  d.value.forEach fun e => do
    if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq].contains (e.getAppFn.constName?.getD .anonymous) then
      for x in e.getAppArgs do
        if let some n := x.int? then unless (← found.get).contains n do found.modify (·.push n)
  return (← found.get)[:4].toArray

/-- Numbers that may get smaller with every call. -/
def measuresOf (args : Array Expr) (routes : Array (Array Step × Option (Array Expr))) : MetaM (Array Expr) := do
  let s ← Sizes.of args
  let mut out := s.nodes
  if s.nodes.size > 1 then out := out.push (← s.sum).get!
  out := out ++ s.ints ++ s.others
  for x in s.ints do for y in s.ints ++ s.others do
    unless x == y do out := out.push (← mkAppM ``HSub.hSub #[y, x])
  let mut ends : Array Int := #[]
  for (steps, _) in routes do for step in steps do
    let .cond c := step | continue
    for e in argsFirst c #[] do
      if let some n := e.int? then unless ends.contains n || n == 0 do ends := ends.push n
  for x in s.ints do for n in ends do
    out := (out.push (← mkAppM ``HSub.hSub #[int n, x])).push (← mkAppM ``HSub.hSub #[x, int n])
  let natural ← out.mapM fun e => mkAppM ``Int.toNat #[e]
  return natural ++ (← s.ints.mapM fun x => mkAppM ``Int.natAbs #[x])

/-- Say what holds under the same condition at once. -/
def grouped (facts : Array Expr) : Array Expr := Id.run do
  let mut out : Array (Option Expr × Array Expr) := #[]
  for p in facts do
    let (c, p) := match p with
      | .forallE _ c p _ => if p.hasLooseBVars then (none, p) else (some c, p)
      | _ => (none, p)
    if let some i := out.findIdx? fun (d, _) => c.isSome && d == c then out := out.modify i fun (d, ps) => (d, ps.push p)
    else out := out.push (c, #[p])
  return out.map fun (c, ps) => match c with
    | some c => .forallE `h c (conj ps) .default
    | none => conj ps

/-- The hypotheses on the way through a function, given `facts` about the results of self calls. -/
def Function.hyps (fn : Function) (steps : Array Step) (facts : Array Expr) : MetaM (Array Expr) :=
  steps.flatMapM fun
    | .cond c => return #[c]
    | .own args => return grouped (facts.map (·.beta (args.push (fn.valueAt args))))

def Function.guess (fn : Function) (args : Array Expr) (tree : Tree) (guarded : Bool) (positive := false) : TacticM Guess := do
  let R ← product fn.results
  let abs (e : Expr) : MetaM Expr := mkLambdaFVars args e
  let routes := tree.routes
  let constants ← ruleConstants
  let sizes ← Sizes.of args
  let mut domain ← fromTypes args
  if let some sum ← sizes.sum then domain := domain.push (← mkAppM ``LT.lt #[sum, int (← manyNodes)])
  if guarded then domain := domain ++ (← guards args sizes.ints)
  -- A number that every self call passes on may have to be positive, as in a function that subtracts it.
  if positive then domain := domain ++ (← sizes.ints.mapM fun x => le (int 1) x)
  -- The facts are functions of the arguments and the result.
  let about (use : Array Expr → MetaM (Array Expr)) : MetaM (Array Expr) := withLocalDeclD `r R fun r => do
    (← use (← fields fn.results.size r)).mapM (mkLambdaFVars (args.push r))
  -- Each self call, with what comes before it.
  let mut calls : Array (Array Step × Array Expr) := #[]
  for (steps, _) in routes do
    for h : i in [0:steps.size] do
      if let .own a := steps[i] then
        unless calls.any fun (s, b) => s == steps[:i].toArray && a == b do calls := calls.push (steps[:i].toArray, a)
  domain := domain ++ (← fromCalls args (calls.map (·.2)))
  let small := (← routes.flatMapM fun (_, xs?) => (xs?.getD #[]).filterMapM (bitsOf? ·)).toList.eraseDups.toArray
  -- Drop what does not hold until nothing changes.
  let stable (domain known facts : Array Expr) (fixed : Bool) : TacticM (Array Expr × Array Expr) := do
    let mut (domain, facts) := (domain, facts)
    repeat
      let before := (domain, facts)
      unless fixed do
        for (steps, a) in calls do
          let goals := domain.map (·.replaceFVars args a)
          domain := keep domain (← followFrom args (domain ++ (← fn.hyps steps (known ++ facts))) goals)
      for (steps, results?) in routes do
        let some results := results? | continue
        let r ← tuple results
        let goals ← facts.mapM fun p => openTuples (p.beta (args.push r))
        facts := keep facts (← followFrom args (domain ++ (← fn.hyps steps (known ++ facts))) goals)
      if before.1.size == domain.size && before.2.size == facts.size then break
    return (domain, facts)
  let base ← about fromTypes
  let first := (← about fun rs => do
    let numbers ← (← rs.flatMapM leaves).filterM fun r => return (← whnfR (← inferType r)).isConstOf ``Int
    numbers.flatMapM fun r => small.flatMapM (smallRange · r)) ++ (← about (guesses args · constants))
  let (domain', facts) ← stable domain #[] (base ++ first) false
  domain := domain'
  -- Does it end, and never panic?
  let ms ← measuresOf args routes
  let mut ok := ms.map fun _ => true
  for (steps, a) in calls do
    let goals ← ms.mapM fun m => mkAppM ``LT.lt #[m.replaceFVars args a, m]
    ok := ok.zipWith (· && ·) (← followFrom args (domain ++ (← fn.hyps steps facts)) goals)
  let some measure := (keep ms ok)[0]? | throwError "no measure"
  for (steps, results?) in routes do
    if results?.isNone then
      unless (← followFrom args (domain ++ (← fn.hyps steps facts)) #[mkConst ``False])[0]! do throwError "may panic"
  -- More may be true under conditions.
  let mut facts := facts
  let missing := first.filter (!facts.contains ·)
  let under (c p : Expr) : TacticM Expr := lambdaTelescope p fun xs p => do mkLambdaFVars xs (← mkArrow (c.replaceFVars args xs[:args.size].toArray) p)
  -- A number that a function with pointers only passes on says nothing about them.
  let changing := if sizes.nodes.isEmpty then sizes.ints else sizes.ints.filter fun x =>
    calls.any fun (_, a) => (args.zip a).any fun (y, z) => y != z && y.containsFVar x.fvarId!
  let all ← guards args changing
  unless all.isEmpty do
    let c := conj all
    let more ← missing.mapM (under c)
    facts := facts ++ (← stable domain facts more true).2
    let mut special := #[]
    for x in changing do
      for d in #[← le (int 1) x, ← mkEq x (int 0)] do
        for p in missing do
          unless facts.contains (← under c p) do special := special.push (← under (mkAnd c d) p)
    facts := facts ++ (← stable domain facts special true).2
  return ⟨domain, facts, ← abs measure⟩

/-! ### Proving them -/

theorem Done.known {U R α : Type} (any : Nonempty U) {some : Nonempty R} {run : U → Nat → Nat → α} {done : R → α} {P : R → Prop} {y : R}
    (inj : ∀ x y, done x = done y → x = y) (h : Done run (done y)) (p : P y) :
    Known (fun x => Done run (done x)) P (pick some fun x => Done run (done x)) y :=
  Known.leaf (fun _ _ h k => inj _ _ (h.unique any k)) h p

theorem Ends.known {R α : Type} {some : Nonempty R} {run : Nat → α} {done : R → α} {P : R → Prop} {y : R}
    (inj : ∀ x y, done x = done y → x = y) (h : Ends run (done y)) (p : P y) :
    Known (fun x => Ends run (done x)) P (pick some fun x => Ends run (done x)) y :=
  Known.leaf (fun _ _ h k => inj _ _ (h.unique k)) h p

theorem Ends.at {α β : Type} {run : Nat → α} {step : Nat → β} {x : α} {y : β} (h : Ends step y)
    (same : ∀ f, step f = y → run (f + 1) = x) : Ends run x :=
  h.elim fun n hn => sooner ⟨n, fun f hf => same f (hn f hf)⟩

theorem of_both {p : Prop} (c : Prop) [Decidable c] (yes : c → p) (no : ¬ c → p) : p :=
  if h : c then yes h else no h

/-- A proof that the type of a result has a value. -/
partial def nonempty (t : Expr) : TacticM Expr := proveBy (mkApp (mkConst ``Nonempty [1]) t)
  `(tactic| first
    | infer_instance
    | exact ⟨0⟩
    | (refine ⟨?_⟩; repeat (first | exact 0 | exact false | exact [] | constructor)))

/-- Prove from `h`, that the code of `fn` ends in some way, that `fn` does. -/
def Function.finish (fn : Function) (args : Array Expr) (y v h : Expr) (rest? : Option Expr) : TacticM Expr := do
  let goal ← fn.ends args (← doneOf fn.done fn.results.size y)
  let some (_, U) := fn.loop | return ← mkAppOptM ``sooner #[none, goal.getArg! 1, goal.getArg! 2, h]
  let run := goal.getArg! 2
  let step ← withLocalDeclD `f (mkConst ``Nat) fun f => do mkLambdaFVars #[f] (fn.body args f)
  let v ← openTerm v
  let ns := fn.done.getPrefix.getPrefix
  -- Without the inputs that the pass does not use, it is the same.
  let same ← withLocalDeclsDND #[(`u, U), (`b, mkConst ``Nat), (`k, mkConst ``Nat)] fun xs => do
    let after ← match rest? with
      | none => pure v
      | some r => pure (((← inferType r).getArg! 2).beta xs)
    let type ← mkArrow (← mkEq (← fn.pass args xs[0]! xs[1]!) v) (← mkEq (run.beta #[xs[0]!, xs[1]!, mkNatSucc xs[2]!]) after)
    mkLambdaFVars xs (← proveBy type `(tactic| (intro h; simp only [$(mkIdent (`_root_ ++ ns ++ `run)):ident]; rw [h])))
  match rest? with
  | none => mkExpectedTypeHint (← mkAppOptM ``Done.last #[none, none, run, step, v, h, same]) goal
  | some r => mkExpectedTypeHint (← mkAppOptM ``Done.next #[none, none, run, (← inferType r).getArg! 2, step, v, (← inferType r).getArg! 3, h, same, r]) goal

structure Prover where
  fn : Function
  guess : Guess
  args : Array Expr
  /-- `fun x => …` for the arguments. -/
  E : Expr
  P : Expr
  /-- The hypothesis for smaller arguments, a function of these with proofs that
  they are smaller and in the domain. -/
  ih : Expr
  inj : Expr
  inhabited : Expr

/-- Prove what `tree` says about the result `x` of the code in `e`. Where that
panics, prove that it gives `other`, because the code never gets there. -/
partial def Prover.go (p : Prover) (f : Expr) (tree : Tree) (e : Expr) (other : Expr) (hyps : Array (Expr × Expr))
    (use : Expr → Expr → TacticM Expr) : TacticM Expr := do
  let type ← inferType e
  let R ← product p.fn.results
  let x := p.fn.valueAt p.args
  let goalFor (y : Expr) : Expr := mkAppN (mkConst ``Known) #[R, p.E, p.P, x, y]
  let onFuel (x : Expr) : TacticM Expr := mkLambdaFVars #[f] x
  let (e, stuck) ← next e
  let own (args : Array Expr) (use : Expr → Array (Expr × Expr) → TacticM Expr) : TacticM Expr := do
    let domain := p.guess.domain.map (·.replaceFVars p.args args)
    let less ← mkAppM ``LT.lt #[p.guess.measure.beta args, p.guess.measure.beta p.args]
    let inside ← proveFrom p.args hyps (conj domain)
    let smaller ← proveFrom p.args hyps less
    let known := mkApp2 (p.ih.beta #[← tuple args]) smaller inside
    let known ← mkExpectedTypeHint known (← openTuples (← Core.betaReduce (← inferType known)))
    let facts ← mkAppM ``Known.facts #[known]
    let says := conj (grouped (← p.guess.facts.mapM fun q => openTuples (q.beta (args.push (p.fn.valueAt args)))))
    let rest ← withLocalDeclD `seen says fun h => do mkLambdaFVars #[h] (← use (← mkAppM ``Known.ends #[known]) (hyps.push (says, h)))
    return mkApp rest facts
  let some s := stuck | do
    let proof := mkApp2 (mkConst ``Ends.const) type e
    match tree with
    | .leaf xs => do
      let y ← tuple xs
      let facts := conj (grouped (← p.guess.facts.mapM fun q => openTuples (q.beta (p.args.push y))))
      let h ← proveFrom p.args hyps facts
      let ends ← p.fn.finish p.args y e (← use e proof) none
      return mkAppN (mkConst (if p.fn.loop.isSome then ``Done.known else ``Ends.known)) (← knownArgs p y ends h)
    | .next args _ => own args fun rest hyps => do
      let y := p.fn.valueAt args
      let facts := conj (grouped (← p.guess.facts.mapM fun q => openTuples (q.beta (p.args.push y))))
      let h ← proveFrom p.args hyps facts
      let ends ← p.fn.finish p.args y e (← use e proof) (some rest)
      return mkAppN (mkConst ``Done.known) (← knownArgs p y ends h)
    | _ => mkFalseElim (goalFor other) (← proveFrom p.args hyps (mkConst ``False))
  let part ← inferType s
  let rest ← withLocalDeclD `z part fun z => mkLambdaFVars #[z, f] (put e s z)
  if let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs then
    let .branch c' dec' yes no := tree | throwError "another tree"
    let side (branch : Expr) (t : Tree) (other : Expr) (lemm : Name) (c' : Expr) : TacticM Expr := withLocalDeclD `h c' fun h => do
      let body ← p.go f t (put e s branch) other (hyps.push (c', h)) fun v q => do
        let same := mkAppN (mkConst lemm [1]) #[c, dec, h, α, a, b]
        use v (mkAppN (mkConst ``Ends.swap) #[part, type, ← onFuel s, ← onFuel branch, rest, v, ← onFuel same, q])
      mkLambdaFVars #[h] body
    if yes.panics || no.panics then
      let y ← tree.term R other
      return mkAppN (mkConst ``of_both) #[goalFor y, c', dec', ← side a yes y ``if_pos c', ← side b no y ``if_neg (mkNot c')]
    let motive ← withLocalDeclD `z R fun z => mkLambdaFVars #[z] (goalFor z)
    let (y, n) := (← yes.term R x, ← no.term R x)
    return mkAppN (mkConst ``of_ite) #[R, motive, c', dec', y, n, ← side a yes x ``if_pos c', ← side b no x ``if_neg (mkNot c')]
  let some call ← p.fn.stuck? s | throwError "cannot follow {s}"
  let stepTo (tree : Tree) (ends : Expr) (hyps : Array (Expr × Expr)) : TacticM Expr :=
    p.go f tree (put e s call.gives) other hyps fun v q =>
      do use v (mkAppN (mkConst ``Ends.step) #[part, type, ← onFuel s, call.gives, rest, v, ends, q])
  match call.other with
  | none =>
    let .own args tree := tree | throwError "another tree"
    own args (stepTo tree)
  | some ns =>
    let h := mkAppN (mkConst (ns ++ `ends)) call.args
    let .forallE _ dom _ _ ← whnfR (← inferType h) | throwError "no domain"
    let h := mkApp h (← proveFrom p.args hyps dom)
    let h ← if lastName ns == "loop" then mkAppM ``Done.ends #[h, ← tuple call.unused] else pure h
    let h ← if p.fn.loop.isSome then pure h else mkAppM ``later #[h]
    stepTo tree h hyps
where
  knownArgs (p : Prover) (y ends h : Expr) : TacticM (Array Expr) := do
    -- E is `fun x => Ends run (done x)`.
    let R ← product p.fn.results
    withLocalDeclD `x R fun x => do
      let e := p.E.beta #[x]
      let k := e.getAppNumArgs
      let (α, run, last) := (e.getArg! (k - 3), e.getArg! (k - 2), e.getArg! (k - 1))
      let first ← match p.fn.loop with
        | some (_, U) => pure #[U, R, α, ← nonempty U]
        | none => pure #[R, α]
      return first ++ #[p.inhabited, run, ← mkLambdaFVars #[x] last, p.P, y, p.inj, ends, h]

/-! ### Adding the theorems -/

def addTheorem (name : Name) (type proof : Expr) : MetaM Unit := do
  let (type, proof) := (← instantiateMVars type, ← instantiateMVars proof)
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })

/-- The function `n`, which calls itself. -/
def recursive (ns : Name) : MetaM Function := do
  let n := ns ++ `implementation
  let types ← forallTelescope (← inferType (mkConst n)) fun xs _ => xs.pop.mapM (inferType ·)
  let done := ns ++ `Step.done
  let some (.defnInfo invoke) := (← getEnv).find? (ns ++ `invoke) | throwError "another model"
  return { ns, value := ns ++ `value, types, results := ← ctorTypes done, done
           body := fun args f => invoke.value.beta (#[mkApp (mkConst (ns ++ `runRec)) f] ++ args ++ #[mkNatSucc f])
           ends := fun args x => do
             let run ← withLocalDeclD `f (mkConst ``Nat) fun f => mkLambdaFVars #[f] (mkAppN (mkConst n) (args.push f))
             mkAppM ``Ends #[run, x] }

/-- The loop of a function. -/
def looping (ns : Name) : MetaM Function := do
  let (step, run, done) := (ns ++ `step, ns ++ `run, ns ++ `Step.done)
  let (own, all) := (← slots step false, ← slots step true)
  let types ← forallTelescope (← inferType (mkConst step)) fun xs _ => xs.mapM (inferType ·)
  let pick (s : Slot) := (types.zip own).filterMap fun (x, t) => if s == t then some x else none
  let (used, unused) := (pick .used, pick .unused)
  let U ← product unused
  -- The arguments in their order, from those that matter and the others.
  let place (slots : Array Slot) (args us : Array Expr) (b k : Expr) : Array Expr := Id.run do
    let mut (out, args, us) := (#[], args.toList, us.toList)
    for t in slots do
      match t with
      | .budget => out := out.push b
      | .count => out := out.push k
      | .used => if let x :: rest := args then (out, args) := (out.push x, rest)
      | .unused => if let x :: rest := us then (out, us) := (out.push x, rest)
    return out
  let some (.defnInfo pass) := (← getEnv).find? step | throwError "no loop"
  return { ns := ns ++ `loop, value := ns ++ `loop ++ `value, types := used, results := ← ctorTypes done, done
           loop := some (used.size - (← ctorTypes (ns ++ `Step.next)).size, U)
           -- What it never uses is not in the code any more.
           body := fun args f => pass.value.beta (place own args (unused.map fun _ => f) f f)
           pass := fun args u b => return mkAppN (mkConst step) (place own args (← fields unused.size u) b b)
           ends := fun args x => do
             let run ← withLocalDeclsDND #[(`u, U), (`b, mkConst ``Nat), (`k, mkConst ``Nat)] fun xs => do
               mkLambdaFVars xs (mkAppN (mkConst run) (place all args (← fields unused.size xs[0]!) xs[1]! xs[2]!))
             mkAppM ``Done #[run, x] }

/-- Add the theorem `written` to a function, which rule_loop.lean looks for. The
theorem `ends` is there already. -/
def addWritten (ns : Name) : MetaM Unit := do
  let n := ns ++ `ends
  forallTelescope (← inferType (mkConst n)) fun xs e => do
    let h := mkAppN (mkConst n) xs
    let (run, x) := (e.getArg! 1, e.appArg!)
    let type ← withLocalDeclD `f (mkConst ``Nat) fun f => do
      mkForallFVars (xs.push f) (← mkArrow (← mkAppM ``LE.le #[← mkAppM ``Ends.least #[h], f]) (← mkEq (run.beta #[f]) x))
    addTheorem (ns ++ `written) type (← mkLambdaFVars xs (← mkAppM ``Ends.after #[h]))

/-- Add what is known about a function to the environment. -/
def Function.learn (fn : Function) : TacticM Unit := do
  let R ← product fn.results
  let A ← product fn.types
  let count := fn.types.size
  let inhabited ← nonempty R
  let withArgs (use : Array Expr → TacticM Expr) : TacticM Expr :=
    withLocalDeclsDND (fn.types.mapIdx fun i t => (Name.mkSimple s!"a{i}", t)) fun args => do mkLambdaFVars args (← use args)
  let gives (args : Array Expr) : TacticM Expr := withLocalDeclD `x R fun x => do
    mkLambdaFVars #[x] (← fn.ends args (← doneOf fn.done fn.results.size x))
  let value ← withArgs fun args => do return mkApp3 (mkConst ``pick) R inhabited (← gives args)
  addDecl (.defnDecl { name := fn.value, levelParams := [], type := ← inferType value, value, hints := .opaque, safety := .safe })
  let inj ← withLocalDeclsDND #[(`x, R), (`y, R)] fun xs => do
    let done (x : Expr) := doneOf fn.done fn.results.size x
    let type ← mkForallFVars xs (← mkArrow (← mkEq (← done xs[0]!) (← done xs[1]!)) (← mkEq xs[0]! xs[1]!))
    proveBy type `(tactic| (intro x y h; injection h <;> first | assumption | ((repeat' apply Prod.ext) <;> assumption)))
  discard <| withLocalDeclsDND (fn.types.mapIdx fun i t => (Name.mkSimple s!"a{i}", t)) fun args => do
    let read ← withLocalDeclD `f (mkConst ``Nat) fun f => do
      fn.read (args[:(fn.loop.map (·.1)).getD 0].toArray) (fn.body args f)
    let guess ← try fn.guess args read false catch _ => try fn.guess args read true catch _ => fn.guess args read true true
    let x := fn.valueAt args
    let facts := conj (grouped (← guess.facts.mapM fun q => openTuples (q.beta (args.push x))))
    let domain := conj guess.domain
    let term ← read.term R x
    let P (args : Array Expr) : TacticM Expr := withLocalDeclD `x R fun x => do
      mkLambdaFVars #[x] (conj (grouped (← guess.facts.mapM fun q => openTuples (q.beta (args.push x)))))
    let says ← mkArrow domain (mkAppN (mkConst ``Known) #[R, ← gives args, ← P args, x, term])
    let m ← onTuple A count guess.measure
    let Q ← onTuple A count (← mkLambdaFVars args says)
    let step ← withLocalDeclD `a A fun a => do
      let inner ← do
        let smaller ← withLocalDeclD `b A fun b => do
          mkForallFVars #[b] (← mkArrow (← mkAppM ``LT.lt #[m.beta #[b], guess.measure.beta args]) (Q.beta #[b]))
        withLocalDeclD `ih smaller fun ih => withLocalDeclD `h domain fun h => do
          let body ← withLocalDeclD `f (mkConst ``Nat) fun f => do
            let p : Prover := { fn, guess, args, E := ← gives args, P := ← P args, ih, inj, inhabited }
            p.go f read (fn.body args f) x #[(domain, h)] fun _ q => return q
          mkLambdaFVars (args ++ #[ih, h]) body
      let ih ← withLocalDeclD `b A fun b => do
        mkForallFVars #[b] (← mkArrow (← mkAppM ``LT.lt #[m.beta #[b], m.beta #[a]]) (Q.beta #[b]))
      withLocalDeclD `ih ih fun ih => do mkLambdaFVars #[a, ih] (mkAppN inner ((← fields count a).push ih))
    let proof ← mkLambdaFVars args (mkAppN (mkConst ``induct) #[A, m, Q, step, ← tuple args])
    addTheorem (fn.ns ++ `known) (← mkForallFVars args says) proof
    withLocalDeclD `h domain fun h => do
      let k := mkAppN (mkConst (fn.ns ++ `known)) (args.push h)
      let add (name : Name) (type proof : Expr) : TacticM Unit := do
        addTheorem (fn.ns ++ name) (← mkForallFVars (args.push h) type) (← mkLambdaFVars (args.push h) (← mkExpectedTypeHint proof type))
      add `ends (← fn.ends args (← doneOf fn.done fn.results.size x)) (← mkAppM ``Known.ends #[k])
      add `unfold (← mkEq x term) (← mkAppM ``Known.same #[k])
      add `facts facts (← mkAppM ``Known.facts #[k])
    return value
  if fn.loop.isNone then addWritten fn.ns

/-- Prove `T` by following `e`, which may use the fuel `f`, in each of its cases. -/
partial def cases (f T e : Expr) (vars : Array Expr) (hyps : Array (Expr × Expr))
    (use : Expr → Expr → Array (Expr × Expr) → TacticM Expr) : TacticM Expr := do
  let type ← inferType e
  let onFuel (x : Expr) : TacticM Expr := mkLambdaFVars #[f] x
  let (e, stuck) ← next e
  let some s := stuck | use e (mkApp2 (mkConst ``Ends.const) type e) hyps
  let part ← inferType s
  let rest ← withLocalDeclD `z part fun z => mkLambdaFVars #[z, f] (put e s z)
  if let (``ite, #[α, c, dec, a, b]) := s.getAppFnArgs then
    let side (branch : Expr) (lemm : Name) (c' : Expr) : TacticM Expr := withLocalDeclD `h c' fun h => do
      mkLambdaFVars #[h] <| ← cases f T (put e s branch) vars (hyps.push (c', h)) fun v q hyps => do
        let same := mkAppN (mkConst lemm [1]) #[c, dec, h, α, a, b]
        use v (mkAppN (mkConst ``Ends.swap) #[part, type, ← onFuel s, ← onFuel branch, rest, v, ← onFuel same, q]) hyps
    let c' ← openTerm c
    return mkAppN (mkConst ``dite [0]) #[T, c, dec, ← side a ``if_pos c', ← side b ``if_neg (mkNot c')]
  let some call ← (default : Function).stuck? s | throwError "cannot follow {s}"
  let some ns := call.other | throwError "cannot follow {s}"
  let h := mkAppN (mkConst (ns ++ `ends)) call.args
  let .forallE _ dom _ _ ← whnfR (← inferType h) | throwError "no domain"
  let h := mkApp h (← proveFrom vars hyps dom)
  let h ← if lastName ns == "loop" then mkAppM ``Done.ends #[h, ← tuple call.unused] else pure h
  cases f T (put e s call.gives) vars hyps fun v q hyps => do
    use v (mkAppN (mkConst ``Ends.step) #[part, type, ← onFuel s, call.gives, rest, v, h, q]) hyps

/-- Say what a function with a loop returns, once its loop is known. -/
def learnWhole (ns : Name) : TacticM Unit := do
  let n := ns ++ `implementation
  let types ← forallTelescope (← inferType (mkConst n)) fun xs _ => xs.pop.mapM (inferType ·)
  withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"a{i}", t)) fun args => do
    let mut domain ← fromTypes args
    if let some sum ← (← Sizes.of args).sum then domain := domain.push (← mkAppM ``LT.lt #[sum, int (← manyNodes)])
    let inside := conj domain
    let (results, run) ← withLocalDeclD `f (mkConst ``Nat) fun f => do
      let e := mkAppN (mkConst n) (args.push f)
      let .leaf results ← (default : Function).read #[] e | throwError "more than one case"
      return (results, ← mkLambdaFVars #[f] e)
    let T ← mkAppM ``Ends #[run, mkAppN (mkConst (ns ++ `Step.done)) results]
    withLocalDeclD `h inside fun h => do
      let proof ← withLocalDeclD `f (mkConst ``Nat) fun f => do
        cases f T (run.beta #[f]) args #[(inside, h)] fun _ p _ => return p
      addTheorem (ns ++ `ends) (← mkForallFVars (args.push h) T) (← mkLambdaFVars (args.push h) (← mkExpectedTypeHint proof T))
  addWritten ns

/-- The functions of the model that call themselves and the loops over linked
types, those that others call first. -/
def candidates : MetaM (Array (Name × Bool)) := do
  let some i := (← getEnv).getModuleIdx? `Model | return #[]
  let mut out := #[]
  for n in (← getEnv).header.moduleData[i.toNat]!.constNames do
    if lastName n == "runRec" then out := out.push (n.getPrefix, false)
    if lastName n == "run" && (← getEnv).contains (n.getPrefix ++ `step) then
      let types ← ctorTypes (n.getPrefix ++ `Step.next)
      if ← types.anyM fun t => return (← linked? t).isSome then out := out.push (n.getPrefix, true)
  return out.qsort fun a b => a.1.getNumParts > b.1.getNumParts

/-! ### Proving a rule -/

/-- Whether `e` is a number, also in the form in which simp writes unsigned ones. -/
def isNumeral (e : Expr) : Bool :=
  (number? e).isSome || e.isAppOfArity ``BitVec.ofNat 2 && (number? e.appArg!).isSome

/-- Which arguments the conditions of a function look at. Another one does not help to know what a call does. -/
def lookedAt (ns : Name) : MetaM (Array Bool) := do
  forallTelescope (← inferType (mkConst (ns ++ `unfold))) fun xs same => do
    let some (_, _, body) := same.eq? | return #[]
    let conds := (argsFirst body #[]).filterMap fun e => if e.isAppOfArity ``ite 5 then some (e.getArg! 1) else none
    return xs.pop.map fun x => conds.isEmpty || conds.any (·.containsFVar x.fvarId!)

/-- Whether numbers among the arguments decide what a call does first, so `same` says something new. -/
def decides (args : Array Expr) (same : Expr) : TacticM Bool := do
  unless args.any isNumeral do return false
  let some (_, _, body) := (← instantiateMVars (← inferType same)).eq? | return false
  unless body.isAppOfArity ``ite 5 do return false
  let holds (p : Expr) : TacticM Bool := return (← linear? p).isSome ||
    (← limited 20000 (otherwise := none) <| withMainContext do return some (← proveBy p `(tactic| decide))).isSome
  holds (body.getArg! 1) <||> holds (mkNot (body.getArg! 1))

/-- Take the calls of known functions out of a goal: say what one call does if it
gets a known node or a constant, until nothing is left. -/
elab "unfold_calls" : tactic => do
  let failed : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}
  let learned ← IO.mkRef {}
  let rec go : Nat → TacticM Unit
    | 0 => return
    | n + 1 => do
      evalTactic (← `(tactic| ((try linked_simp); all_goals split_facts)))
      if (← getUnsolvedGoals).isEmpty then return
      -- An argument that depends on a condition has to be known first.
      let inCall ← withMainContext do
        for e in ← allTerms do
          if let some (_, args) ← valueCall? e then
            for a in args do
              if (a.find? (·.isAppOfArity ``ite 5)).isSome then return true
        return false
      if inCall then
        evalTactic (← `(tactic| split_if))
        -- What one case learns is not there in the next one.
        let (failedHere, learnedHere) := (← failed.get, ← learned.get)
        let mut left := []
        for g in ← getUnsolvedGoals do
          setGoals [g]
          failed.set failedHere
          learned.set learnedHere
          go n
          left := left ++ (← getUnsolvedGoals)
        setGoals left
        return
      let known (ns : Name) (args : Array Expr) : MetaM Bool := do (args.zip (← lookedAt ns)).anyM fun (a, looked) => do
        unless looked do return false
        if a.isAppOf ``List.nil || a.isAppOf ``List.cons then return true
        let some t ← linkedType? a | return false
        return a.isAppOf (t ++ `node) || a.isConstOf (t ++ `null)
      let some (e, ns, args) ← withMainContext do
        for e in ← allTerms do
          if (← failed.get).contains e then continue
          if let some (ns, args) ← valueCall? e then
            if (← known ns args) || args.any isNumeral then return some (e, ns, args)
        return none
        | return
      discard <| learnResults `facts (fun ns args => return !(← known ns args)) learned
      let h := mkAppN (mkConst (ns ++ `unfold)) args
      let same? ← limited 20000 (otherwise := none) <| withMainContext do
        let .forallE _ dom _ _ ← whnfR (← inferType h) | throwError "no domain"
        return some (mkApp h (← proveBy dom `(tactic| in_domain)))
      let use ← match same? with
        | some same => withMainContext do pure (← known ns args) <||> decides args same
        | none => pure false
      if use then replaceBy (return same?.get!) else failed.modify (·.insert e)
      go n
  go 24

/-- Say what each call in the goal does first, and keep the call. The calls in
what it does are left as they are. -/
elab "first_steps" : tactic => do
  let calls ← withMainContext do (← allTerms).filterM fun e => return (← valueCall? e).isSome
  if calls.isEmpty then throwError "no call"
  discard <| learnResults `unfold (fun ns args => return calls.contains (mkAppN (mkConst (ns ++ `value)) args)) (← IO.mkRef {})

/-- Use each induction hypothesis for the other variables, `v0` and so on, as they
are. If a function adds to an argument, use it for the integer 0 as well. -/
elab "use_hypotheses" : tactic => do
  let adds ← withMainContext do
    (← allTerms).anyM fun e => do
      let some (ns, _) ← valueCall? e | return false
      return (← getEnv).contains (ns ++ `sum)
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    for zero in if adds then [false, true] else [false] do
      let some h ← limited 20000 (otherwise := none) <| withMainContext do
        let mut h := d.toExpr
        let mut type ← instantiateMVars d.type
        let mut i := 0
        let mut zeros := false
        let hypothesis := type.isArrow && d.userName.eraseMacroScopes.toString.endsWith "_ih"
        unless hypothesis || type.isForall && !type.isArrow do return none
        for _ in [0:40] do
          let .forallE _ t _ _ := type | break
          if ← isProp t then
            -- What does not follow at once stays a condition.
            let some proof ← limited 10000 (otherwise := none) (some <$> proveBy t `(tactic| in_domain)) | break
            h := mkApp h proof
          else
            let some x := (← getLCtx).findFromUserName? (.mkSimple s!"v{i}") | return none
            i := i + 1
            unless ← isDefEq x.type t do return none
            let isInt := t.isConstOf ``Int
            if zero && isInt then zeros := true
            h := mkApp h (if zero && isInt then int 0 else x.toExpr)
          type ← instantiateMVars (← inferType h)
        return if zero && !zeros then none else some h
        | continue
      learn (return h)

/-- A function that adds to an argument gives the sum of that argument and what it
gives for 0. The equations for this come from the theorems `sum` and from hypotheses. -/
elab "split_sums" : tactic => do
  for _ in [0:12] do
    let same? ← limited 40000 (otherwise := none) <| withMainContext do
      let mut laws := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          let type ← instantiateMVars d.type
          if type.isForall && type.getForallBody.isAppOfArity ``Eq 3 then laws := laws.push d.toExpr
      for e in ← allTerms do
        let some (ns, args) ← valueCall? e | continue
        for law in if (← getEnv).contains (ns ++ `sum) then laws.push (mkConst (ns ++ `sum)) else laws do
          let (xs, _, type) ← forallMetaTelescope (← instantiateMVars (← inferType law))
          let some (_, x, y) := type.eq? | continue
          unless ← isDefEq x e do continue
          -- The sum of 0 and the same says nothing.
          let y ← instantiateMVars y
          if (← valueCalls y).contains e then continue
          for x in xs do
            if ← isProp (← inferType x) then
              unless ← x.mvarId!.isAssigned do x.mvarId!.assign (← proveBy (← instantiateMVars (← inferType x)) `(tactic| first | in_domain | (wrapped_facts; in_domain)))
          let proof ← instantiateMVars (mkAppN law xs)
          unless args.isEmpty || proof.hasExprMVar do return some proof
      return none
    let some same := same? | return
    replaceBy (return same)

theorem add_swap {n : Nat} (x y z : BitVec n) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

/-- Fails if there is a goal. The tactic `done` would end the whole search. -/
elab "nothing_left" : tactic => do
  unless (← getUnsolvedGoals).isEmpty do throwError "open goals"

/-- Close an equation of sums that wrap around. -/
macro "same_sums" : tactic => `(tactic| (
  (try simp only [decide_eq_true_eq] at *)
  (try simp only [*])
  simp only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_neg, Int.sub_eq_add_neg, BitVec.mul_add, BitVec.add_mul, BitVec.mul_comm, BitVec.add_assoc, BitVec.add_comm, add_swap,
    BitVec.reduceOfInt, BitVec.zero_add, BitVec.add_zero]
  nothing_left))

macro "recursion_settle" : tactic => `(tactic| (
  recursion_start <;> first
  | recursion_last
  | (loop_facts <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))

/-- Write each unsigned number in the same way, because grind takes 1 and 1#64 for
different numbers. The kernel does not accept what it proves from that. -/
macro "one_form" : tactic => `(tactic| try simp only [BitVec.ofNat_eq_ofNat] at *)

macro "recursion_unfold" : tactic => `(tactic| (
  (try split_facts); unfold_calls <;> (repeat' split_if) <;> (try use_hypotheses) <;> (try split_facts) <;> first
  | recursion_settle
  | ((try function_facts) <;> one_form <;> grind)
  | (split_sums; same_sums)))

/-- For rules that need only the first step of a function and what is known of the calls after it. -/
macro "recursion_first" : tactic => `(tactic| (
  (try split_facts); first_steps <;> (repeat' split_if) <;> recursion_settle))

/-- Prove for a function that gets a linked value and adds to one of its integers, that it does no more with it. -/
def learnSum (ns : Name) : TacticM Unit := do
  let unfold := mkConst (ns ++ `unfold)
  let type ← inferType unfold
  forallTelescope type fun xs same => do
    let some (R, e, body) := same.eq? | return
    unless (← whnfR R).isConstOf ``Int do return
    let args := e.getAppArgs
    let some x ← args.findM? fun a => return (← linkedType? a).isSome | return
    let calls := (← valueCalls body).filter (·.getAppFn == e.getAppFn)
    for i in [0:args.size] do
      unless (← whnfR (← inferType args[i]!)).isConstOf ``Int do continue
      let some width := calls.findSome? fun c =>
        ((c.getArg! i).find? (·.isAppOfArity ``BitVec.ofInt 2)).map (·.getArg! 0) | continue
      let zero := mkAppN e.getAppFn (args.set! i (int 0))
      let sum ← mkAppM ``BitVec.toInt #[mkApp2 (mkConst ``BitVec.ofInt) width (← add args[i]! zero)]
      let others := args.filter (· != x)
      let dom ← inferType xs.back!
      let goal ← mkForallFVars (#[x] ++ others) (← mkArrow dom (← mkEq e sum))
      let proof? ← limited 200000 (otherwise := none) <| withLCtx {} {} do
        return some (← proveBy goal `(tactic| (
          intro x; induction x <;> (intros; split_facts; unfold_calls <;> (repeat' split_if) <;> split_sums <;> first | same_sums | recursion_settle))))
      let some proof := proof? | continue
      addTheorem (ns ++ `sum) (← mkForallFVars (args.push xs.back!) (← mkEq e sum)) (← mkLambdaFVars (args.push xs.back!) (mkAppN proof (#[x] ++ others ++ #[xs.back!])))
      return

def inTactic (run : TacticM Unit) : Command.CommandElabM Unit := Command.liftTermElabM do
  let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  discard <| Tactic.run m.mvarId! do
    run
    (← getMainGoal).assign (mkConst ``True.intro)

/-- Learn what the functions of the model do. What this cannot follow is left out. -/
elab "learn_functions" : command => do
  for (ns, loop) in ← Command.liftTermElabM candidates do
    let own := if loop then ns ++ `loop else ns
    let learn : TacticM Unit := do (← if loop then looping ns else recursive ns).learn
    for step in [learn, if loop then learnWhole ns else pure (), learnSum own] do
      let saved ← get
      try
        inTactic <| withTheReader Core.Context ({ · with maxRecDepth := 4000 }) step
        if (← get).messages.hasErrors then throwError "not followed"
      catch e =>
        set saved
        trace[Meta.debug] "{ns}: {e.toMessageData}"
        unless (← getEnv).contains (own ++ `facts) do break

/-! ### Calculating -/

/-- Whether a value is given in numbers. -/
partial def constant? (e : Expr) : Bool :=
  isNumeral e || e.isConstOf ``Bool.true || e.isConstOf ``Bool.false || (e.isAppOfArity ``Prod.mk 4 && constant? (e.getArg! 2) && constant? e.appArg!) ||
    e.isAppOfArity ``List.nil 1 || (e.isAppOfArity ``List.cons 3 && constant? (e.getArg! 1) && constant? e.appArg!)

/-- The first call with constants whose result `e` needs. What an `if` returns
does not matter before its condition is known. -/
partial def constantCall? (e : Expr) : MetaM (Option (Expr × Name × Array Expr)) := do
  let within (es : Array Expr) : MetaM (Option (Expr × Name × Array Expr)) := do
    for a in es do
      if let some found ← constantCall? a then return found
    return none
  unless e.isApp do return none
  if e.isAppOfArity ``ite 5 then return ← within #[e.getArg! 1]
  if let some found ← within e.getAppArgs then return some found
  let some (ns, args) ← valueCall? e | return none
  return if args.all constant? then some (e, ns, args) else none

/-- The proofs of what calls give, and how many more there may be. -/
structure Results where
  known : Std.HashMap Expr Expr := {}
  left : Nat := 400

/-- A proof that a call with constants gives a constant. -/
partial def calculated (results : IO.Ref Results) (e : Expr) (ns : Name) (args : Array Expr) : TacticM Expr := do
  if let some h := (← results.get).known[e]? then return h
  if (← results.get).left == 0 then throwError "too many calls"
  results.modify fun r => { r with left := r.left - 1 }
  let h := mkAppN (mkConst (ns ++ `unfold)) args
  let .forallE _ dom _ _ ← whnfR (← inferType h) | throwError "no domain"
  let mut proof := mkApp h (← proveBy dom `(tactic| in_domain))
  let some (_, _, body) := (← inferType proof).eq? | throwError "no equation"
  let mut body := body
  let context ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  repeat
    let (r, _) ← simp body context #[← Simp.getSimprocs]
    proof ← mkEqTrans proof (← r.getProof)
    body := r.expr
    let some (call, ns, args) ← constantCall? body | break
    let same ← calculated results call ns args
    let some (type, _, y) := (← inferType same).eq? | throwError "no equation"
    let rest ← withLocalDeclD `z type fun z => mkLambdaFVars #[z] (put body call z)
    proof ← mkEqTrans proof (← mkCongrArg rest same)
    body := rest.beta #[y]
  unless constant? body do throwError "no constant"
  let done ← mkAuxTheorem (← mkEq e body) (← instantiateMVars proof)
  results.modify fun r => { r with known := r.known.insert e done }
  return done

/-- Replace all calls with constants by what they give. -/
def calculate (results : IO.Ref Results) : TacticM Unit := do
  for _ in [0:100] do
    if (← getUnsolvedGoals).isEmpty then return
    let some (e, ns, args) ← withMainContext do
      for e in ← allTerms do
        if let some (ns, args) ← valueCall? e then if args.all constant? then return some (e, ns, args)
      return none
      | return
    -- The proof is for all goals, so it uses no hypothesis.
    let same ← withLCtx {} {} <| calculated results e ns args
    replaceBy (return same)
    evalTactic (← `(tactic| try simp only [↓reduceIte] at *))

theorem next_value {Q : Prop} {x k n : Int} (h : k ≤ x) (hn : n = k + 1) (this : x = k → Q) (rest : n ≤ x → Q) : Q :=
  if e : x = k then this e else rest (by omega)

/-- An integer that a call gets and that has few values: the first one, the last one and a proof for the first. -/
def fewValues? : TacticM (Option (Expr × Int × Int × Expr)) := withMainContext do
  let mut vars := #[]
  let mut near : Array Int := #[]
  for e in ← allTerms do
    if let some n := e.int? then near := near ++ #[n - 1, n, n + 1]
    if let some (_, args) ← valueCall? e then
      for x in args do
        if x.isFVar && !vars.contains x then if (← whnfR (← inferType x)).isConstOf ``Int then vars := vars.push x
  let ends := (near.qsort (· < ·)).toList.eraseDups
  for x in vars do
    let mut first := none
    for n in ends.reverse do
      if let some h ← linear? (← le (int n) x) then
        first := some (n, h)
        break
    let some (n, h) := first | continue
    for m in ends do
      if m < n || m > n + 64 then continue
      if (← linear? (← le x (int m))).isSome then return some (x, n, m, h)
  return none

/-- Calculate a goal, for each value of the integers in it. -/
partial def calculateAll (results : IO.Ref Results) : TacticM Unit := do
  calculate results
  if (← getUnsolvedGoals).isEmpty then return
  let some (x, first, last, h) ← fewValues? | evalTactic (← `(tactic| recursion_settle))
  let mut (g, h) := (← getMainGoal, h)
  for n in [0:(last - first + 1).toNat] do
    let k := first + n
    let (here, rest, proof) ← g.withContext do
      let Q ← g.getType
      let here ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (← mkEq x (int k)) Q)
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (← le (int (k + 1)) x) Q)
      return (here, rest, mkAppN (mkConst ``next_value) #[Q, x, int k, int (k + 1), h, ← mkDecideProof (← mkEq (int (k + 1)) (← add (int k) (int 1))), here, rest])
    g.assign proof
    let (e, here) ← here.mvarId!.intro1P
    setGoals [(← subst here e)]
    calculateAll results
    let (h', rest) ← rest.mvarId!.intro1P
    (g, h) := (rest, mkFVar h')
  setGoals [g]
  evalTactic (← `(tactic| (exfalso; linear)))

/-- Calculate, for rules with few inputs. -/
elab "recursion_calculate" : tactic => do
  let constant ← withMainContext do
    (← allTerms).anyM fun e => do return ((← valueCall? e).map (·.2.all constant?)).getD false
  unless constant || (← fewValues?).isSome do throwError "nothing to calculate"
  calculateAll (← IO.mkRef {})

theorem constant_run {α : Type} {x y : α} (h : ∃ _ : Nat, x = y) : x = y := h.elim fun _ h => h

/-- A rule in one of its cases: the inputs, what is known and what is to be proved. -/
structure Case where
  vars : Array Expr
  hyps : Array (Expr × Expr)
  goal : Expr

def Case.statement (c : Case) (vars : Array Expr := c.vars) : MetaM Expr := do
  mkForallFVars vars (← (c.hyps.map (·.1)).foldrM (mkArrow · ·) c.goal)

/-- The calls of known functions in a case. -/
def Case.calls (c : Case) : MetaM (Array (Name × Array Expr)) := do
  let mut out := #[]
  for e in (c.hyps.map (·.1)).push c.goal |>.foldl (fun out e => argsFirst e out) #[] do
    if let some call ← valueCall? e then out := out.push call
  return out

/-- Prove a case by induction on the pointer or slice `x`. -/
def Case.byInduction (c : Case) (x : Expr) : TacticM Expr := do
  let others := c.vars.filter (· != x)
  let names := others.zipIdx.map fun (_, i) => Name.mkSimple s!"v{i}"
  let all ← mkForallFVars (#[x] ++ others) (← (c.hyps.map (·.1)).foldrM (mkArrow · ·) c.goal)
  let ids := names.map mkIdent
  let proof ← withLCtx {} {} <| proveBy all `(tactic| (
    intro x; induction x <;> (intro $ids*; intros; recursion_unfold)))
  return mkAppN proof (#[x] ++ others ++ c.hyps.map (·.2))

/-- Ways to put together what a function gives for two lists: the sum, the larger
or the smaller number, or whether it is true for one or for both. -/
def joins (f x y : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← inferType x)
  if t.isConstOf ``Bool then return #[mkApp2 (mkConst ``or) x y, mkApp2 (mkConst ``and) x y]
  unless t.isConstOf ``Int do return #[]
  let either (a b : Expr) : MetaM Expr := do mkAppM ``ite #[← le a b, y, x]
  let sums ← forallTelescope (← inferType (mkConst (f.constName!.getPrefix ++ `unfold))) fun _ same => do
    let some w := same.find? (·.isAppOfArity ``BitVec.ofInt 2) | return #[]
    return #[← mkAppM ``BitVec.toInt #[mkApp2 (mkConst ``BitVec.ofInt) (w.getArg! 0) (← add x y)]]
  return sums ++ #[← either x y, ← either y x]

/-- What a function `f` gives for a list that a call builds from two lists, as
Append does, or from an empty one, as Reverse does. The proof is for any two
lists. Returns facts about the calls in the case, with proofs. -/
def Case.built (c : Case) : TacticM (Array (Expr × Expr)) := do
  let mut out := #[]
  let mut seen : Array Expr := #[]
  for e in (c.hyps.map (·.1)).push c.goal |>.foldl (fun out e => argsFirst e out) #[] do
    if seen.contains e then continue
    seen := seen.push e
    let some (_, args) ← valueCall? e | continue
    let some j ← (Array.range args.size).findM? fun j => return (← linkedType? args[j]!).isSome && (← valueCall? args[j]!).isSome | continue
    let inner := args[j]!
    let given := inner.getAppArgs
    let type ← inferType inner
    let some null := (← linked? (← whnfR type)).map fun n => mkConst (n ++ `null) | continue
    let #[k, i] ← (Array.range given.size).filterM fun k => do isDefEq (← inferType given[k]!) type | continue
    let (i, k) := if given[k]! == null then (k, i) else (i, k)
    -- The lists come first, and then all the other arguments.
    let rest := (Array.range given.size).filter fun n => n != i && n != k
    let more := (Array.range args.size).filter (· != j)
    let values := #[given[k]!, given[i]!] ++ rest.map (given[·]!) ++ more.map (args[·]!)
    let names ← values.mapIdxM fun n v => return (Name.mkSimple s!"x{n}", ← inferType v)
    let found ← withLocalDeclsDND names fun xs => do
      let (x, y) := (xs[0]!, xs[1]!)
      let fill (args : Array Expr) (places : Array Nat) (from_ : Nat) := places.zipIdx.foldl (fun args (p, n) => args.set! p xs[from_ + n]!) args
      let f (l : Expr) := mkAppN e.getAppFn ((fill args more (2 + rest.size)).set! j l)
      let whole := f (mkAppN inner.getAppFn (((fill given rest 2).set! i y).set! k x))
      let some sum ← (← Sizes.of #[x, y]).sum | return none
      let inside := conj ((← fromTypes xs).push (← mkAppM ``LT.lt #[sum, int (← manyNodes)]))
      for join in ← joins e.getAppFn (f x) (f y) do
        let goal ← mkForallFVars xs (← mkArrow inside (← mkEq whole join))
        let proof? ← limited 100000 (otherwise := none) <| withLCtx {} {} do
          return some (← proveBy goal `(tactic| (
            intro x; induction x <;> (intros; split_facts; unfold_calls <;> (repeat' split_if) <;> split_sums <;> unfold_calls <;> (repeat' split_if) <;>
              first | same_sums | recursion_settle | (one_form; grind)))))
        if let some proof := proof? then return some proof
      return none
    let some proof := found | continue
    let h := mkAppN proof values
    let .forallE _ dom _ _ ← instantiateForall (← inferType proof) values | continue
    let some h ← limited 40000 (otherwise := none) (return some (mkApp h (← proveFrom c.vars c.hyps dom))) | continue
    let fact ← instantiateMVars (← inferType h)
    unless c.hyps.any (·.1 == fact) do out := out.push (fact, h)
  return out

partial def Case.prove (c : Case) (again := 2) : TacticM Expr := do
  let whole (t : TacticM Syntax) : TacticM Expr := do
    let all ← c.statement
    return mkAppN (← withLCtx {} {} <| proveBy all t) (c.vars ++ c.hyps.map (·.2))
  let mut attempts : Array (TacticM Expr) := #[whole `(tactic| (intros; recursion_settle))]
  let calls ← c.calls
  attempts := attempts.push (whole `(tactic| (intros; split_facts; recursion_calculate)))
  attempts := attempts.push (whole `(tactic| (intros; recursion_unfold)))
  unless calls.isEmpty do attempts := attempts.push (whole `(tactic| (intros; recursion_first)))
  for x in c.vars do
    if ((← linkedType? x).isSome || (← whnfR (← inferType x)).isAppOf ``List) && calls.any fun (_, args) => args.contains x then
      attempts := attempts.push (c.byInduction x)
  for attempt in attempts do
    if let some proof ← limited 400000 (otherwise := none) (some <$> attempt) then return proof
  -- The facts have calls of their own, as for the reverse of a reverse.
  if again != 0 then
    let more ← c.built
    unless more.isEmpty do return ← Case.prove { c with hyps := c.hyps ++ more } (again - 1)
  throwError "no proof of {c.goal}"

/-- Prove that a rule returns true, if it runs only functions that are known.
The goal is `∃ fuel, rule fuel = .done true`, or `rule = true` without fuel. -/
elab "recursion_rule" : tactic => do
  let g ← popMainGoal
  g.withContext do
    let T ← instantiateMVars (← g.getType)
    let mut vars := #[]
    let mut hyps := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← isProp d.type then hyps := hyps.push (← instantiateMVars d.type, d.toExpr) else vars := vars.push d.toExpr
    let (fuel, eq) := match T.getAppFnArgs with
      | (``Exists, #[_, .lam _ _ eq _]) => (true, eq)
      | _ => (false, T)
    g.assign <| ← withLocalDeclD `vergo_fuel (mkConst ``Nat) fun f => do
      let some (α, run, goal) := (eq.instantiate1 f).eq? | throwError "no result"
      cases f T run vars hyps fun v p hyps => do
        let prove (goal : Expr) := Case.prove { vars, hyps, goal }
        let h ← if ← withReducible <| isDefEq α (mkConst ``Bool) then prove (← mkEq (← openTerm v) goal)
          else if v.getAppFn == goal.getAppFn && v.isApp then mkCongrArg v.appFn! (← prove (← mkEq (← openTerm v.appArg!) goal.appArg!))
          else return ← mkFalseElim T (← prove (mkConst ``False))
        let all := mkAppN (mkConst ``Ends.exists) #[α, ← mkLambdaFVars #[f] run, v, goal, p, h]
        return if fuel then all else mkAppN (mkConst ``constant_run) #[α, run, goal, all]

end RuleRecursion
