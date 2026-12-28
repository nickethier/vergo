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

/-- The part of `e` that runs first, and what waits for its result. -/
partial def focus (e : Expr) : Expr × (Expr → Expr) :=
  if e.getAppFn.constName? == some `Vergo.Outcome.bind && e.getAppNumArgs == 4 then
    let (x, rest) := focus (e.getArg! 2)
    (x, fun x => mkAppN e.getAppFn (e.getAppArgs.set! 2 (rest x)))
  else (e, id)

/-- Give the value `v` of the first step `x` to the `bind` that waits for it. -/
partial def goOn (e x v : Expr) : Expr :=
  if e.getArg! 2 == x then (mkApp (e.getArg! 3) v).headBeta
  else mkAppN e.getAppFn (e.getAppArgs.set! 2 (goOn (e.getArg! 2) x v))

inductive Next where
  | go (g : MVarId)
  | split (g : MVarId) (c : Expr)
  | finish (g : MVarId)

def unfoldOnce (e : Expr) : MetaM (Option Expr) := do
  let some body ← delta? e | return none
  return some body.headBeta

/-- One step of the code on the left of the goal. -/
def Rules.step (r : Rules) (g : MVarId) : TacticM Next := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some (type, lhs, rhs) := target.eq? | return .finish g
  let (x, fill) := focus lhs
  let replace (new : Simp.Result) : MetaM MVarId := do
    let to ← mkEq (fill new.expr) rhs
    match new.proof? with
    | none => g.replaceTargetDefEq to
    | some h =>
      let α ← inferType x
      let f := mkLambda `x .default α (mkApp3 target.getAppFn type (fill (.bvar 0)) rhs)
      g.replaceTargetEq to (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq target to))
  if x.isAppOfArity ``ite 5 then
    match ← r.decide? (x.getArg! 1) with
    | .ok (h, yes) => return .go (← replace (← choose x h yes))
    | .error c =>
      if let some new ← r.join? x then return .go (← replace new)
      return .split g ((firstIf? c).elim c (·.getArg! 1))
  let some name := x.getAppFn.constName? | return .finish g
  if name == `Vergo.Outcome.done then
    let v ← r.eval x.appArg!
    let same ← mkCongrArg x.appFn! (← v.getProof)
    if x == lhs then return .finish (← replace { expr := mkApp x.appFn! v.expr, proof? := same })
    if v.expr != x.appArg! then return .go (← replace { expr := mkApp x.appFn! v.expr, proof? := same })
    -- The innermost `bind` that waits for the value.
    return .go (← g.replaceTargetDefEq (← mkEq (goOn lhs x v.expr) rhs))
  if name == `Vergo.Outcome.panic then return .finish g
  if r.code.contains name then
    -- Go computes the arguments before it calls a function.
    let mut new : Simp.Result := { expr := x.getAppFn }
    for a in x.getAppArgs do new ← Simp.mkCongr new (← r.eval a)
    let some body ← unfoldOnce new.expr | return .finish g
    return .go (← replace { new with expr := body, proof? := ← new.proof?.mapM fun h => do mkExpectedTypeHint h (← mkEq x body) })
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
elab "run_steps " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let env ← getEnv
  let mut code : NameSet := {}
  let mut values : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  for l in lemmas.getElems do
    let steps ← match l with
      | `(Lean.Parser.Tactic.simpLemma| $x:ident) => do
        let some n ← observing? (realizeGlobalConstNoOverload x) | pure none
        let some (.defnInfo info) := env.find? n | pure none
        let out ← forallTelescope info.type fun _ t => return t
        pure (if out.getAppFn.constName? == some `Vergo.Outcome then some n else none)
      | _ => pure none
    match steps with
    | some n => code := code.insert n
    | none => values := values.push l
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
  try
    withCurrHeartbeats <| tryCatchRuntimeEx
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
