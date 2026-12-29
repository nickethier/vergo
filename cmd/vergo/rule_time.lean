/- A proof step for rules about times. It puts what time_facts.lean says about the
   calls of package time in their place. What is left are whole numbers. Vergo compiles
   this once, so it finds the definitions and the facts of a model by name. -/
namespace RuleTimes

open Lean Meta Elab Tactic RuleArithmetic

/-- A hypothesis that says `p`. -/
def known? (p : Expr) : TacticM (Option Expr) := withMainContext do
  for d in (← getLCtx).decls.toArray.reduceOption do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == p then return d.toExpr
  return none

/-- Drop a case that cannot happen. -/
def prune : TacticM Unit := do evalTactic (← `(tactic| all_goals try (exfalso; omega)))

/-- Make sure that the hypotheses say whether `t` has a monotonic reading. The
result is none when this split the goal, and otherwise a proof that `t` is valid
and one that it has a reading or has none. -/
def facts? (t : Expr) : TacticM (Option (Expr × Expr × Bool)) := do
  let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | throwError "a time that may not be valid"
  let reads := mkApp (mkConst `Vergo.Time.mono) t
  if let some h ← known? reads then return (valid, h, true)
  if let some h ← known? (mkNot reads) then return (valid, h, false)
  learn (mkAppM `Proof.RuleTimes.total_range #[valid])
  learn (mkAppM `Proof.RuleTimes.ext_range #[valid])
  let c ← withMainContext <| Term.exprToSyntax reads
  evalTactic (← `(tactic| by_cases reads : $c))
  let [yes, no] ← getGoals | throwError "no cases"
  setGoals [yes]
  let some h ← known? reads | throwError "no case"
  let some valid ← known? (mkApp (mkConst `Vergo.Time.Valid) t) | throwError "no case"
  learn (mkAppM `Proof.RuleTimes.total_mono #[valid, h])
  setGoals ((← getGoals) ++ [no])
  prune
  return none

/-- A proof that a whole number fits into an int64. -/
def inRange (d : Expr) : TacticM Expr := do
  if let (``BitVec.toInt, #[_, b]) := d.getAppFnArgs then return ← withMainContext <| mkAppM `Proof.RuleTimes.toInt_range #[b]
  let limit (n : Int) := toExpr n
  let some low ← linear? (← withMainContext <| mkAppM ``LE.le #[limit (-9223372036854775808), d]) | throwError "a number that may not fit"
  let some high ← linear? (← withMainContext <| mkAppM ``LE.le #[d, limit 9223372036854775807]) | throwError "a number that may not fit"
  withMainContext do mkExpectedTypeHint (← mkAppM ``And.intro #[low, high]) (mkApp (mkConst `Vergo.Time.InRange) d)

/-- Split what is known about a new time into single facts. -/
elab "time_cases" : tactic => do
  let g ← getMainGoal
  let some d ← g.withContext do (← getLCtx).findDeclM? fun d => do
    let t ← instantiateMVars d.type
    let several := t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2
    return if !d.isImplementationDetail && several && (t.find? fun e => e.isConstOf `Vergo.Time.Valid || e.isConstOf `Vergo.Time.mono).isSome then some d else none
    | throwError "nothing to split"
  replaceMainGoal ((← g.cases d.fvarId).toList.map (·.mvarId))

/-- Put the other side of the equation that `build` proves in the place of a call.
simp also finds it in the instances that decide a condition. -/
def calculate (build : MetaM Expr) : TacticM Unit := withMainContext do
  let rule ← Term.exprToSyntax (← build)
  evalTactic (← `(tactic| simp only [$rule:term] at *))

/-- Use what `build` proves about the time `e`, which becomes an unknown time. -/
def makeTime (e : Expr) (build : MetaM Expr) : TacticM Unit := do
  learn build
  let e ← withMainContext <| Term.exprToSyntax e
  evalTactic (← `(tactic| (obtain ⟨made, same⟩ : ∃ made, $e = made := ⟨_, rfl⟩; simp only [same] at *; clear same)))
  evalTactic (← `(tactic| repeat' time_cases))
  prune

/-- The call to unknown code that returned the time `e`. -/
def answer? (e : Expr) : Option (Expr × Expr) :=
  (e.find? (·.isAppOfArity `Vergo.Time.answer 2)).map fun a => (a.appFn!.appArg!, a.appArg!)

/-- Deal with one call whose arguments are known times. -/
elab "time_step" : tactic => do
  for e in ← allTerms do
    if hasIf e then continue
    match e.getAppFnArgs with
    | (`Vergo.Time.add, #[t, d]) =>
      let some (valid, h, reads) ← facts? t | return
      let fits ← inRange d
      return ← makeTime e (mkAppM (if reads then `Proof.RuleTimes.add_mono else `Proof.RuleTimes.add_plain) #[valid, h, fits])
    | (`Vergo.Time.utc, #[t]) =>
      let some (valid, _, _) ← facts? t | return
      return ← makeTime e (mkAppM `Proof.RuleTimes.utc_facts #[valid])
    | (`Vergo.Time.loc, #[t]) =>
      let some (valid, _, _) ← facts? t | return
      return ← makeTime e (mkAppM `Proof.RuleTimes.loc_facts #[valid])
    | (`Vergo.Time.moved, #[t, l]) =>
      let some (valid, _, _) ← facts? t | return
      return ← makeTime e (mkAppM `Proof.RuleTimes.moved_facts #[l, valid])
    | (`Vergo.Time.fromUnix, #[s, n]) =>
      let (s, n) := (← inRange s, ← inRange n)
      return ← makeTime e (mkAppM `Proof.RuleTimes.fromUnix_facts #[s, n])
    | (`Vergo.Time.fromMilli, #[m]) =>
      let m ← inRange m
      return ← makeTime e (mkAppM `Proof.RuleTimes.fromMilli_facts #[m])
    | (.str record "mk", #[_, _, l]) =>
      let some mono := (← getEnv).find? `Vergo.Time.mono | continue
      unless mono.type.isForall && mono.type.bindingDomain!.isConstOf record do continue
      if let some (key, part) := answer? e then return ← makeTime e (mkAppM `Proof.RuleTimes.answer_facts #[key, part, l])
      if e.hasFVar then continue
      return ← makeTime e do
        let valid ← mkDecideProof (mkApp (mkConst `Vergo.Time.Valid) e)
        let wall ← mkDecideProof (mkNot (mkApp (mkConst `Vergo.Time.mono) e))
        let total := mkApp (mkConst `Vergo.Time.total) e
        let n ← whnfD total
        let digits ← whnfD n.appArg!
        let some digits := digits.rawNatLit? <|> digits.nat? | throwError "not a number"
        let n : Int := if n.isAppOf ``Int.negSucc then -digits - 1 else digits
        mkAppM ``And.intro #[valid, ← mkAppM ``And.intro #[wall, ← mkDecideProof (← mkEq total (toExpr n))]]
    | (f, #[t, u]) =>
      let some lemm := [(`Vergo.Time.sub, `Proof.RuleTimes.sub_gap), (`Vergo.Time.before, `Proof.RuleTimes.before_gap), (`Vergo.Time.after, `Proof.RuleTimes.after_gap), (`Vergo.Time.equal, `Proof.RuleTimes.equal_gap),
        (`Vergo.Time.compare, `Proof.RuleTimes.compare_gap)].lookup f | continue
      let some (vt, ht, mt) ← facts? t | return
      let some (vu, hu, mu) ← facts? u | return
      calculate (mkAppM lemm #[vt, vu])
      if mt && mu then calculate (mkAppM `Proof.RuleTimes.gap_mono #[ht, hu])
      else calculate do
        let both ← mkAppM ``And #[mkApp (mkConst `Vergo.Time.mono) t, mkApp (mkConst `Vergo.Time.mono) u]
        let not ← withLocalDeclD `h both fun h => do
          let absurd ← if mt then pure (mkApp hu (← mkAppM ``And.right #[h])) else pure (mkApp ht (← mkAppM ``And.left #[h]))
          mkLambdaFVars #[h] absurd
        mkAppM `Proof.RuleTimes.gap_wall #[not]
      return
    | (f, #[t]) =>
      let some lemm := [(`Vergo.Time.isZero, `Proof.RuleTimes.isZero_total), (`Vergo.Time.unix, `Proof.RuleTimes.unix_total), (`Vergo.Time.unixMilli, `Proof.RuleTimes.unixMilli_total),
        (`Vergo.Time.unixMicro, `Proof.RuleTimes.unixMicro_total), (`Vergo.Time.unixNano, `Proof.RuleTimes.unixNano_total), (`Vergo.Time.nano, `Proof.RuleTimes.nano_total)].lookup f | continue
      let some (valid, _, _) ← facts? t | return
      return ← calculate (mkAppM lemm #[valid])
    | _ => continue
  throwError "no times"

end RuleTimes
