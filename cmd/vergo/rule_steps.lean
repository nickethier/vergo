import RuleArithmetic

/- Runs the code of a rule step by step, as Go does, for rules without loops.
   The other proofs first unfold every function and then look at the cases. That
   repeats a struct wherever the code reads one of its fields, so a struct that
   several calls change, one after another, grows with each call. Here each call
   gets a struct in its simplest form, and a condition that is known already has
   only one case. Every step is an equation that Lean checks. -/
namespace RuleSteps
open Lean Meta Elab Tactic RuleArithmetic

theorem skip_yes {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c → a = b) : ite c a b = b := by
  split
  · exact h ‹c›
  · rfl
theorem skip_no {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c → b = a) : ite c a b = a := by
  split
  · rfl
  · exact h ‹¬ c›
theorem has_cons' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (b : β) (m : List (α × β)) (k : α) :
    (((a, b) :: m).lookup k).isSome = if k = a then true else (m.lookup k).isSome := by
  rw [look_cons]; split <;> rfl
theorem has_filter' {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (m : List (α × β)) (k : α) :
    ((m.filter fun e => !(e.1 == a)).lookup k).isSome = if k = a then false else (m.lookup k).isSome := by
  rw [look_filter]; split <;> rfl
theorem has_nil' {α β : Type} [BEq α] (k : α) : (([] : List (α × β)).lookup k).isSome = false := rfl

/-- Settles what the last step of the code returns. -/
syntax "last_step" : tactic

/-- What evaluates the values between the steps. -/
structure Rules where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  /-- The functions that the steps go through. -/
  code : NameSet

def factsOf : MetaM (Array LocalDecl) := do
  (← getLCtx).decls.toArray.reduceOption.filterM fun d =>
    if d.isImplementationDetail then return false else isProp d.type

/-- Evaluate `e` as far as the hypotheses allow. -/
def Rules.eval (r : Rules) (e : Expr) : MetaM Simp.Result := do
  let mut theorems := r.ctx.simpTheorems
  for d in ← factsOf do
    theorems ← theorems.addTheorem (.fvar d.fvarId) d.toExpr
  return (← simp e (r.ctx.setSimpTheorems theorems) r.procs).1

def isTruth (e : Expr) : Option Bool :=
  if e.isConstOf ``True then some true else if e.isConstOf ``False then some false else none

partial def comparesNumbers (e : Expr) : MetaM Bool := do
  match e.getAppFnArgs with
  | (``Not, #[p]) => comparesNumbers p
  | (``And, #[p, q]) | (``Or, #[p, q]) => return (← comparesNumbers p) && (← comparesNumbers q)
  | (``Eq, #[t, _, _]) | (``Ne, #[t, _, _]) | (``LT.lt, #[t, _, _, _]) | (``LE.le, #[t, _, _, _])
  | (``GT.gt, #[t, _, _, _]) | (``GE.ge, #[t, _, _, _]) => return t.isConstOf ``Int || t.isConstOf ``Nat
  | _ => return false

def prove? (p : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  let g ← mkFreshExprSyntheticOpaqueMVar p
  try
    let left ← Tactic.run g.mvarId! (evalTactic (← `(tactic| omega)))
    if left.isEmpty then return some (← instantiateMVars g)
  catch _ => pure ()
  saved.restore
  return none

/-- A condition's value and the proof that it or its negation holds, if known. -/
def Rules.decide? (r : Rules) (c : Expr) : TacticM (Except Expr (Expr × Bool)) := do
  let v ← r.eval c
  match isTruth v.expr with
  | some true => return .ok (← mkOfEqTrue (← v.getProof), true)
  | some false => return .ok (← mkOfEqFalse (← v.getProof), false)
  | none => pure ()
  if ← comparesNumbers v.expr then
    let back (p : Expr) (yes : Bool) : MetaM Expr := do
      let same ← v.getProof
      if yes then mkEqMPR same p else mkEqMPR (← mkCongrArg (mkConst ``Not) same) p
    if let some p ← prove? (mkNot v.expr) then return .ok (← back p false, false)
    if let some p ← prove? v.expr then return .ok (← back p true, true)
  return .error v.expr

/-- `ite c a b` is one of its branches, given a proof about `c`. -/
def choose (e proof : Expr) (yes : Bool) : MetaM Simp.Result := do
  let args := e.getAppArgs
  let h := mkAppN (mkConst (if yes then ``if_pos else ``if_neg) e.getAppFn.constLevels!) #[args[1]!, args[2]!, proof, args[0]!, args[3]!, args[4]!]
  return { expr := if yes then args[3]! else args[4]!, proof? := some h }

/-- Go through the conditions in `a` whose value is known, until `b` is left. -/
partial def Rules.leadsTo (r : Rules) (a b : Expr) : TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  unless a.isAppOfArity ``ite 5 do return none
  let .ok (h, yes) ← r.decide? (a.getArg! 1) | return none
  let next ← choose a h yes
  let some rest ← r.leadsTo next.expr b | return none
  return some (← mkEqTrans next.proof?.get! rest)

/-- Both branches of `ite c a b` go on in the same way, although `a` has another
condition first, as in `if limit > 0 && used >= limit`. -/
def Rules.join? (r : Rules) (e : Expr) : TacticM (Option Simp.Result) := do
  let #[α, c, d, a, b] := e.getAppArgs | return none
  for yes in [true, false] do
    let (long, short) := if yes then (a, b) else (b, a)
    unless long.isAppOfArity ``ite 5 && (long.find? (· == short)).isSome do continue
    let p := if yes then c else mkNot c
    let v ← r.eval p
    let proof ← withLocalDeclD `h p fun h => do
      withLocalDeclD `h' v.expr fun h' => do
        let some same ← r.leadsTo long short | return none
        let same := (← instantiateMVars same).replaceFVar h' (← mkEqMP (← v.getProof) h)
        return some (← mkLambdaFVars #[h] same)
    if let some h := proof then
      let u := e.getAppFn.constLevels!
      return some { expr := short, proof? := some (mkAppN (mkConst (if yes then ``skip_yes else ``skip_no) u) #[α, c, d, a, b, h]) }
  return none

/-- Whether a function with a result of this type is code that can panic or loop. -/
def isOutcome (type : Expr) : Bool := match type.getAppFn.constName? with
  | some n => n == `Vergo.Outcome || n == `Vergo.Run || n.getString! == "Step"
  | none => false

/-- The part of `e` that runs first, what waits for its result, and where that is
in `e`. -/
structure Focus where
  first : Expr
  waiting : Option Expr := none
  fill : Expr → Expr := id
  around : Expr → Expr := id

partial def focus (e : Expr) : MetaM Focus := do
  let some name := e.getAppFn.constName? | return { first := e }
  let last := name.getString!
  let args := e.getAppArgs
  let place ← if let some info ← getMatcherInfo? name then
      pure (if info.numDiscrs == 1 && args.size > info.numParams + 1 then some (info.numParams + 1) else none)
    else if name == `Vergo.Outcome.bind || name == `Vergo.Outcome.bindOr || name == `Vergo.Run.bind then
      args.findIdxM? fun a => return !(← isType a)
    else if last.startsWith "ran" && (last.drop 3).isNat then pure (some (args.size - 1))
    else pure none
  let some i := place | return { first := e }
  let inside ← focus args[i]!
  let put (x : Expr) := mkAppN e.getAppFn (args.set! i x)
  return { first := inside.first, waiting := inside.waiting <|> some e, fill := put ∘ inside.fill
           around := if inside.waiting.isSome then put ∘ inside.around else id }

inductive Next where
  | go (g : MVarId)
  | split (g : MVarId) (c : Expr)
  | finish (g : MVarId)

/-- The body of a function for these arguments. That of a loop is one pass. -/
def unfoldOnce (e : Expr) : MetaM (Option Simp.Result) := do
  let some name := e.getAppFn.constName? | return none
  if name.getString! == "run" then
    for eqn in (← getEqnsFor? name).getD #[] do
      let h ← mkConstWithFreshMVarLevels eqn
      let (xs, _, type) ← forallMetaTelescope (← inferType h)
      let some (_, l, r) := type.eq? | continue
      if ← isDefEq l e then
        return some { expr := (← instantiateMVars r).headBeta, proof? := ← mkExpectedTypeHint (← instantiateMVars (mkAppN h xs)) (← mkEq e (← instantiateMVars r)) }
    return none
  let some body ← delta? e | return none
  return some { expr := body.headBeta }

/-- One step of the code on the left of the goal. -/
def Rules.step (r : Rules) (g : MVarId) : TacticM Next := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some (type, lhs, rhs) := target.eq? | return .finish g
  let at_ ← focus lhs
  let x := at_.first
  let replace (new : Simp.Result) : MetaM MVarId := do
    let to ← mkEq (at_.fill new.expr) rhs
    match new.proof? with
    | none => g.replaceTargetDefEq to
    | some h =>
      let f := mkLambda `x .default (← inferType x) (mkApp3 target.getAppFn type (at_.fill (.bvar 0)) rhs)
      g.replaceTargetEq to (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq target to))
  if x.isAppOfArity ``ite 5 then
    match ← r.decide? (x.getArg! 1) with
    | .ok (h, yes) => return .go (← replace (← choose x h yes))
    | .error c =>
      if let some new ← r.join? x then return .go (← replace new)
      return .split g ((firstIf? c).elim c (·.getArg! 1))
  let some name := x.getAppFn.constName? | return .finish g
  let own ← inferType x
  let arguments : MetaM Simp.Result := do
    -- Go computes the arguments before it calls a function.
    let mut new : Simp.Result := { expr := x.getAppFn }
    for a in x.getAppArgs do new ← Simp.mkCongr new (← if ← isType a then pure { expr := a } else r.eval a)
    return new
  if isOutcome own && (← getEnv).isConstructor name then
    let new ← arguments
    if x == lhs then
      if name.getString! != "done" then
        if let some h ← prove? (mkConst ``False) then
          g.assign (← mkFalseElim target h)
          return .go (← mkFreshExprMVar (mkConst ``True)).mvarId!
        throwError "does not return"
      return .finish (← replace new)
    if new.expr != x then return .go (← replace new)
    let some waiting := at_.waiting | return .finish g
    let body ← if (← getMatcherInfo? waiting.getAppFn.constName!).isSome then pure waiting else pure ((← delta? waiting).getD waiting).headBeta
    return .go (← g.replaceTargetDefEq (← mkEq (at_.around (← whnfCore body)) rhs))
  if r.code.contains name || isOutcome own then
    let new ← arguments
    let some body ← unfoldOnce new.expr | return .finish g
    return .go (← replace (← new.mkEqTrans body))
  if type.isConstOf ``Bool && x == lhs then
    let v ← r.eval x
    if v.expr.isAppOfArity ``ite 5 && v.expr != x then return .go (← replace v)
    return .finish (← replace v)
  return .finish g

/-- Use the case `h : c` or `h : ¬ c` in the rest of the goal. Two unknown values
that are equal become one, and two that are not can be compared in any order. -/
def knownCase (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let some d := (← getLCtx).lastDecl | return [g]
  let p ← instantiateMVars d.type
  if ← comparesNumbers p then
    if let some h ← prove? (mkConst ``False) then
      g.assign (← mkFalseElim (← g.getType) h)
      return []
  if let some (_, a, b) := p.eq? then
    if a.isFVar || b.isFVar then
      if let some g ← observing? (subst g d.fvarId) then return [g]
  if let some (_, a, b) := p.not?.bind (·.eq?) then
    let (_, g) ← (← g.assert `h (mkNot (← mkEq b a)) (← mkAppM ``Ne.symm #[d.toExpr])).intro1
    return [g]
  return [g]

partial def Rules.run (r : Rules) (g : MVarId) (steps : Nat) : TacticM (List MVarId) := do
  if steps == 0 then throwError "too many steps"
  if (← g.getType).isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  checkSystem "steps"
  match ← r.step g with
  | .go g => r.run g (steps - 1)
  | .split g c =>
    setGoals [g]
    let c ← g.withContext <| Term.exprToSyntax c
    evalTactic (← `(tactic| by_cases h : $c))
    let mut left := []
    for g in ← getGoals do
      for g in ← knownCase g do left := left ++ (← r.run g (steps - 1))
    return left
  | .finish g =>
    setGoals [g]
    evalTactic (← `(tactic| last_step))
    getGoals
/-- Run the rule with these definitions, and prove it. -/
elab "run_steps " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext <| Tactic.withoutRecover do
  let env ← getEnv
  let mut code : NameSet := {}
  let mut values : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for l in lemmas.getElems do
    let steps ← match l with
      | `(Lean.Parser.Tactic.simpLemma| $x:ident) => do
        let some n ← observing? (realizeGlobalConstNoOverload x) | pure none
        let some (.defnInfo info) := env.find? n | pure none
        let out ← forallTelescope info.type fun _ t => return t
        pure (if isOutcome out then some n else none)
      | _ => pure none
    match steps with
    | some n => code := code.insert n
    | none => values := values.push l
  if (← getMainTarget).isAppOf ``Exists then
    -- More passes than a loop with a constant limit usually has.
    evalTactic (← `(tactic| refine ⟨12, ?_⟩))
  -- The rule itself is a step even if it only returns a bool.
  if let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).eq? then
    if let some n := lhs.getAppFn.constName? then code := code.insert n
  let stx ← `(tactic| simp only [$values,*, has_cons', has_filter', has_nil', get_cons, get_union, get_filter, get_nil, eq_self,
    ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, decide_eq_true_eq, Bool.not_true, Bool.not_false,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, Bool.true_eq_false, Bool.false_eq_true, reduceCtorEq,
    Option.isSome_some, Option.isSome_none, Option.getD_some, Option.getD_none, ite_self,
    true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, and_self, or_self,
    gt_iff_lt, ge_iff_le, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, Int.reduceLT, Int.reduceLE, Int.reduceEq,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reducePow, Nat.reduceMod,
    Int.reduceToNat, Int.cast_ofNat_Int, BitVec.reduceOfInt, BitVec.reduceToInt, BitVec.reduceOfNat, BitVec.reduceEq,
    Int.zero_add, Int.add_zero])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let g ← getMainGoal
  let saved ← saveState
  let used ← IO.getNumHeartbeats
  -- Lean checks the lemmas that tactics add in the background. If it refused one
  -- there after this attempt has failed, the whole proof would fail.
  try
    withOptions (Elab.async.set · false) <| withCurrHeartbeats <| tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := 100000 * 1000 }) do
        setGoals (← Rules.run { ctx, procs := simprocs, code } g 4000))
      (fun _ => throwError "no proof")
    Tactic.done
  catch e =>
    saved.restore
    -- The next attempts have as many steps as without this one.
    IO.setNumHeartbeats used
    throw e

end RuleSteps
