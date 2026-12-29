import RuleSteps
import RuleLoop

/- Runs a rule step by step past its loops. For each call of a function with a loop,
   it shows that the call ends, and then goes on with any result of it. This proves
   rules about long functions in which a loop is only one of many steps. -/
namespace RuleEnds
open Lean Meta Elab Tactic RuleArithmetic RuleSteps RuleLoop

theorem start {α : Type} {run : Nat → α} {y : α} (h : Ends run y) : ∃ f, run f = y := h.exists rfl
theorem back {α : Type} {a b : Nat → α} {y : α} (h : ∀ f, a f = y → b f = y) (k : Ends a y) : Ends b y := by
  obtain ⟨n, hn⟩ := k
  exact ⟨n, fun f hf => h f (hn f hf)⟩
theorem always {α : Type} {a : Nat → α} {y : α} (h : ∀ f, a f = y) : Ends a y := ⟨0, fun f _ => h f⟩

/-- What `Ends` says about calls that are proved to end, for any lists. -/
abbrev Known := IO.Ref (Array (Expr × Expr))

/-- The goals that say that a call ends. They come last, because they take longer
than the steps, which show whether the results of the loops matter. -/
abbrev Calls := IO.Ref (Array MVarId)

/-- What `goal` says about a call, for any lists in place of those that it gets, and
the lists with proofs that they are short. Most loops end for any list. -/
def forAll (goal : Expr) : TacticM (Expr × Array Expr) := do
  let (``Exists, #[_, .lam _ _ (.app (.app _ (.lam _ _ call _)) _) _]) := goal.getAppFnArgs | throwError "no call"
  let some most ← lengthLimit? | throwError "no limit"
  let places ← (Array.range (call.getAppNumArgs - 1)).filterM fun i => do
    let x := call.getArg! i
    if x.hasLooseBVars then return false
    return (← whnfR (← inferType x)).isAppOfArity ``List 1
  if places.isEmpty then throwError "no lists"
  let lists := places.map (call.getArg! ·)
  let short (x : Expr) : TacticM Expr := do mkAppM ``LE.le #[← lengthOf x, most]
  let proofs ← lists.mapM fun x => do
    proveBy (← short x) `(tactic| ((try simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil]); omega))
  let any ← withLocalDeclsDND (← lists.mapIdxM fun i x => return (Name.mkSimple s!"part{i}", ← inferType x)) fun xs => do
    let sizes ← xs.mapM short
    let other := mkAppN call.getAppFn ((places.zip xs).foldl (fun args (i, x) => args.set! i x) call.getAppArgs)
    let goal := goal.replace fun e => if e == call then some other else none
    mkForallFVars xs (← sizes.foldrM (mkArrow · ·) goal)
  if any.hasFVar || any.hasMVar then throwError "it depends on other inputs"
  return (any, lists ++ proofs)

/-- Prove that a call ends, which `goal` says. -/
def callEnds (known : Known) (goal : Expr) : TacticM Expr := do
  let others ← getGoals
  -- The search has a limit of its own, and does not count for the steps.
  let used ← IO.getNumHeartbeats
  let search (goal : Expr) : TacticM Expr := withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000 }) do
    let proof ← mkFreshExprSyntheticOpaqueMVar goal
    setGoals [(← proof.mvarId!.intros).2]
    withOptions (·.setBool `vergo.any_results true) do
      while !(← getGoals).isEmpty do evalTactic (← `(tactic| ends_rule))
    instantiateMVars proof
  let proof ← try
      let (general, args) ← forAll goal
      if let some (_, proof) := (← known.get).find? (·.1 == general) then pure (mkAppN proof args) else
        let proof ← withLCtx {} {} <| search general
        known.modify (·.push (general, proof))
        pure (mkAppN proof args)
    catch _ => search goal
  setGoals others
  IO.setNumHeartbeats used
  return proof

/-- Go on after a call in the goal `Ends (fun f => code) y`, with any result of it. -/
def pastCall (r : Rules) (calls : Calls) (g : MVarId) (α y f : Expr) (at_ : Focus) : TacticM (Option MVarId) := do
  let x := at_.first
  let some name := x.getAppFn.constName? | return none
  unless name.getString! == "implementation" && x.isApp && x.appArg! == f do return none
  unless (← getEnv).contains (name.getPrefix ++ `run) do return none
  let mut args : Simp.Result := { expr := x.getAppFn }
  for a in x.getAppArgs do
    args ← Simp.mkCongr args (← if a == f || (← isType a) then pure { expr := a } else r.eval a)
  let S ← inferType x
  let done := S.getAppFn.constName! ++ `done
  let types ← ctorTypes done
  let R ← product types
  let call ← mkLambdaFVars #[f] args.expr
  let relation ← withLocalDeclD `r R fun v => do
    mkLambdaFVars #[v] (mkApp3 (mkConst ``Ends) S call (mkAppN (mkConst done) (← fields types.size v)))
  let around ← withLocalDeclD `x S fun z => do mkLambdaFVars #[z, f] (at_.fill z)
  let same ← mkLambdaFVars #[f] (← args.getProof)
  let whole ← mkLambdaFVars #[f] (at_.fill x)
  let given ← mkLambdaFVars #[f] x
  outside #[f] do
    let ended ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Exists [1]) R relation)
    calls.modify (·.push ended.mvarId!)
    let rest ← withLocalDeclsDND (types.mapIdx fun i t => (Name.mkSimple s!"r{i}", t)) fun rs => do
      mkForallFVars rs (mkApp3 (mkConst ``Ends) α ((← whnfCore (mkApp around (mkAppN (mkConst done) rs))).headBeta) y)
    let next ← mkFreshExprSyntheticOpaqueMVar rest
    let proof ← withLocalDeclD `r R fun v => withLocalDeclD `h (relation.beta #[v]) fun h => do
      let vs ← fields types.size v
      let value := mkAppN (mkConst done) vs
      let step := mkAppN (mkConst ``Ends.step) #[S, α, call, value, around, y, h, mkAppN next vs]
      mkLambdaFVars #[v, h] (mkAppN (mkConst ``Ends.swap) #[S, α, given, call, around, y, same, step])
    let goal := mkApp3 (mkConst ``Ends) α whole y
    g.assign (mkAppN (mkConst ``Exists.elim [1]) #[R, relation, goal, ended, proof])
    return some (← next.mvarId!.introNP types.size).2

/-- Prove the goal `Ends (fun f => code) y`. -/
partial def run (r : Rules) (calls : Calls) (g : MVarId) (steps : Nat) : TacticM (List MVarId) := g.withContext do
  if steps == 0 then throwError "too many steps"
  checkSystem "steps"
  let target ← instantiateMVars (← g.getType)
  if let some n := r.largest then if target.sizeWithoutSharing > n then throwError "the goal is too large"
  let #[α, code, y] := target.getAppArgs | throwError "no code"
  let split (g : MVarId) (c : Expr) : TacticM (List MVarId) := do
    setGoals [g]
    let c ← g.withContext <| Term.exprToSyntax c
    evalTactic (← `(tactic| by_cases h : $c))
    let mut left := []
    for g in ← getGoals do
      for g in ← knownCase g do left := left ++ (← run r calls g (steps - 1))
    return left
  -- What to go on with is outside of the scope of `f`.
  let goOn : TacticM (List MVarId) ← withLocalDeclD `f (mkConst ``Nat) fun f => do
    let lhs := code.beta #[f]
    if let some g ← pastCall r calls g α y f (← focus lhs) then return run r calls g (steps - 1)
    let one ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs y)
    let outsideOf (g' : MVarId) (goal : Expr → MetaM Expr) : TacticM MVarId := do
      let type ← instantiateMVars (← g'.getType)
      let some (_, now, _) := type.eq? | throwError "no code"
      let now ← mkLambdaFVars #[f] now
      let step ← withLocalDeclD `h type fun h => do
        g'.assign h
        mkLambdaFVars #[f, h] (← instantiateMVars one)
      let before ← mkLambdaFVars #[f] lhs
      outside #[f] do
        let k ← goal now
        let k' ← mkFreshExprSyntheticOpaqueMVar k
        let k'' ← if k.isAppOf ``Ends then pure k' else pure (mkApp3 (mkConst ``always) α now y |>.app (mkLambda `f .default (mkConst ``Nat) k'))
        g.assign (mkAppN (mkConst ``back) #[α, now, before, y, step, k''])
        return k'.mvarId!
    match ← r.step one.mvarId! with
    | .go g' =>
      if (← g'.getType).isConstOf ``True then
        g'.assign (mkConst ``True.intro)
        g.assign (mkApp4 (mkConst ``always) α code y (← mkLambdaFVars #[f] (← instantiateMVars one)))
        return pure []
      -- A condition that is known, which the step has added.
      if (← g'.getDecl).lctx.decls.size != (← getLCtx).decls.size then
        let c ← g'.withContext do return (← instantiateMVars (← getLCtx).lastDecl.get!.type)
        return split g (c.not?.getD c)
      let g ← outsideOf g' fun now => return mkApp3 (mkConst ``Ends) α now y
      return run r calls g (steps - 1)
    | .split _ c =>
      if c.containsFVar f.fvarId! then throwError "the condition needs fuel"
      return split g c
    | .search .. => throwError "a text to take apart"
    | .finish g' =>
      let g ← outsideOf g' fun now => do
        let .lam _ _ b _ := now | throwError "no code"
        if b.hasLooseBVars then throwError "the code goes on"
        mkEq b y
      return do
        setGoals [g]
        evalTactic (← `(tactic| last_step))
        getGoals
  goOn

/-- Prove a rule that is true for any results of its loops. -/
elab "run_past_loops " "[" lemmas:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext <| Tactic.withoutRecover do
  let (code, values, aboutBytes) ← prepare lemmas.getElems
  evalTactic (← `(tactic| refine start ?_))
  attempt code (values ++ aboutBytes) 150000 (some 2000000) fun r g => do
    let calls : Calls ← IO.mkRef #[]
    let known : Known ← IO.mkRef #[]
    let left ← run r calls g 4000
    unless left.isEmpty do throwError "the results matter"
    for g in ← calls.get do
      g.withContext do g.assign (← callEnds known (← instantiateMVars (← g.getType)))
    return []

end RuleEnds
