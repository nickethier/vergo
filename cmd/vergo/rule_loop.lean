import RuleArithmetic

/- Automatic proofs for Go rules that contain a loop.

   A proof needs facts that hold before every pass, which must include whatever
   makes the result true, and a number that gets smaller on every pass, so that
   the loop ends. This module guesses both from the code. It starts with many
   facts and drops every one that it cannot prove from the others until nothing
   changes. A wrong guess therefore costs time and proves nothing.
   Rules compare numbers, so the guesses are comparisons of loop variables with
   each other, the inputs, lengths and constants, and what the rule returns.
   docs/rules.md says which rules this settles. -/
namespace RuleLoop
open Lean Meta Elab Tactic RuleArithmetic

/-! ### Facts about elements -/

theorem same_element {α : Type} (l : List α) (d : α) (i j : Nat) :
    ¬ i = j ∨ (l[i]?).getD d = (l[j]?).getD d := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

theorem same_element_nat {w : Nat} (l : List (BitVec w)) (d : BitVec w) (i j : Nat) :
    ¬ i = j ∨ ((l[i]?).getD d).toNat = ((l[j]?).getD d).toNat := by
  by_cases h : i = j
  · exact .inr (by rw [h])
  · exact .inl h

/-- Say that elements of one list are equal when their indexes are. -/
elab "element_facts" : tactic => do
  let mut seen : Array Expr := #[]
  for e in ← allTerms do
    let (``Option.getD, #[_, get, d]) := e.getAppFnArgs | continue
    let (``GetElem?.getElem?, #[_, _, _, _, _, l, i]) := get.getAppFnArgs | continue
    if seen.contains e || e.hasLooseBVars then continue
    let bits ← withMainContext do return (← whnfR (← inferType e)).isAppOf ``BitVec
    for other in seen do
      let get := other.getArg! 1
      if get.getArg! 5 == l then
        learn (mkAppM (if bits then ``same_element_nat else ``same_element) #[l, d, i, get.getArg! 6])
    seen := seen.push e

/-! ### Proving several goals from the same hypotheses -/

/-- Carries a goal through tactics that rewrite the hypotheses. -/
def Goal (_ : Nat) (_ : Prop) : Prop := True

macro "loop_facts" : tactic => `(tactic| (
  (repeat' split_if) <;>
  (try simp only [bitvec_to_nat, BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq,
    BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not,
    BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, gt_iff_lt, ge_iff_le, ne_eq, Classical.not_not, Nat.reduceMod,
    BitVec.toNat_ofInt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Int.shiftRight_eq_div_pow,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    Bool.true_eq_false, Bool.false_eq_true, forall_const, false_implies, not_true_eq_false, not_false_eq_true,
    Nat.reducePow, Int.reducePow] at *) <;>
  (try simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *) <;>
  -- Facts learned from a contradiction could replace it.
  (try (exfalso; omega)) <;>
  (try element_facts) <;>
  (try add_facts)))

macro "loop_close" : tactic => `(tactic| first | exact True.intro | omega | grind)

/-- Run a search that may fail or take longer than `thousands` of heartbeats. -/
def limited (thousands : Nat) (search : TacticM α) (otherwise : α) : TacticM α := do
  let saved ← Tactic.saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := thousands * 1000 })
      (Term.withoutErrToSorry search))
    (fun _ => do saved.restore; return otherwise)

/-- Run a tactic as `limited` does. Failing or taking too long is an ordinary
failure, so that the next attempt can start. -/
elab "within " thousands:num " => " t:tacticSeq : tactic => do
  unless ← limited thousands.getNat (do evalTactic t; return true) false do throwError "attempt failed"

def closes (goal : Expr) (tactic : Syntax) (thousands : Nat) : TacticM Bool :=
  limited thousands (otherwise := false) do
    let m ← mkFreshExprSyntheticOpaqueMVar goal
    return (← Tactic.run m.mvarId! (evalTactic tactic)).isEmpty

/-- Which of `goals` follow from `hyps` for all values of `vars`. With `hard`,
goals outside linear arithmetic get a second, slower attempt. -/
def follow (hard : Bool) (vars hyps goals : Array Expr) : TacticM (Array Bool) := do
  if goals.isEmpty then return #[]
  let tags := goals.mapIdx fun i g => mkApp2 (mkConst ``Goal) (toExpr i) g
  let all ← mkForallFVars vars (← (hyps ++ tags).foldrM (mkArrow · ·) (mkConst ``False))
  let start ← Tactic.saveState
  let result ← limited 400000 (otherwise := goals.map fun _ => false) do
    let mut ok := goals.map fun _ => true
    let m ← mkFreshExprSyntheticOpaqueMVar all
    for g in ← Tactic.run m.mvarId! (evalTactic (← `(tactic| (intros; loop_facts)))) do
      let mut g := g
      let mut left := #[]
      for d in (← g.getDecl).lctx do
        if let (``Goal, #[i, p]) := (← instantiateMVars d.type).getAppFnArgs then
          let some i := i.nat? | throwError "no goal number"
          left := left.push (i, p)
          g ← g.tryClear d.fvarId
      for (i, p) in left do
        if ok[i]! then
          let good ← g.withContext do
            if ← closes p (← `(tactic| (intros; first | exact True.intro | omega))) 20000 then return true
            if hard then closes p (← `(tactic| grind)) 20000 else return false
          ok := ok.set! i good
    return ok
  start.restore
  return result

/-! ### Reading the loop -/

/-- One way through a pass: the conditions that lead there and the outcome. In
between uses, each is a function of the loop variables. -/
structure Path where
  conds : Array Expr
  outcome : Expr
  deriving Inhabited

def Path.at (p : Path) (states : Array Expr) : Path :=
  ⟨p.conds.map (·.beta states), p.outcome.beta states⟩

def isOutcome (e : Expr) (name : String) : Bool :=
  match e.getAppFn with
  | .const (.str _ s) _ => s == name
  | _ => false

/-- What a returned Bool says. -/
def meaning (b : Expr) : MetaM Expr := do
  if b.isAppOfArity ``decide 2 then return b.getArg! 0
  if b.isConstOf ``Bool.true then return mkConst ``True
  if b.isConstOf ``Bool.false then return mkConst ``False
  mkEq b (mkConst ``Bool.true)

/-- What has to hold at the end of a path that leaves the loop. -/
def Path.needs (p : Path) : MetaM Expr :=
  if isOutcome p.outcome "done" then meaning p.outcome.appArg! else return mkConst ``False

/-- Replace the generated definitions by what they stand for. -/
def expand (names : Array Name) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    if !names.contains n then return .continue
    match ← delta? e with
    | some e => return .visit e.headBeta
    | none => return .continue)

partial def paths (e : Expr) (conds : Array Expr := #[]) : Array Path :=
  match e.getAppFnArgs with
  | (``ite, #[_, c, _, a, b]) => paths a (conds.push c) ++ paths b (conds.push (mkNot c))
  | _ => #[⟨conds, e⟩]

/-- Leave out the paths that cannot happen and the conditions that always hold. -/
def feasible (states : Array Expr) (ps : Array Path) (relevant : Expr → Bool := fun _ => true) :
    TacticM (Array Path) := do
  let mut out := #[]
  for p in ps do
    let mut conds := #[]
    let mut possible := true
    for c in p.conds do
      if relevant c then
        let r ← follow false states conds #[c, mkNot c]
        if r[1]! then possible := false; break
        if r[0]! then continue
      conds := conds.push c
    if possible then out := out.push ⟨conds, p.outcome⟩
  return out

/-- The loop in the goal `∃ f, run inputs f init = .done true`. -/
structure Loop where
  inputs : Array Expr
  init : Array Expr
  step : Expr

def loopOf (slots : Nat) (names : Array Name) : TacticM Loop := withMainContext do
  let (``Exists, #[_, .lam _ _ eq _]) := (← instantiateMVars (← getMainTarget)).getAppFnArgs | throwError "no loop"
  let some (_, run, _) := eq.eq? | throwError "no loop"
  let args := run.getAppArgs
  unless run.getAppFn.isConstOf `run && args.size > slots do throwError "no loop"
  let inputs := args[:args.size - slots - 1].toArray
  return ⟨inputs, args[args.size - slots:].toArray, ← expand (names.push `step) (mkAppN (mkConst `step) inputs)⟩

def Loop.withStates [Inhabited α] (l : Loop) (use : Array Expr → TacticM α) : TacticM α := do
  let decls ← l.init.mapIdxM fun i e => do return (Name.mkSimple s!"s{i}", ← inferType e)
  withLocalDeclsDND decls use

/-- The loop variables after a pass that goes on. -/
def Loop.after (l : Loop) (p : Path) : Array Expr :=
  let args := p.outcome.getAppArgs
  args[args.size - l.init.size:].toArray

/-! ### Guessing -/

def isNumber (e : Expr) : MetaM Bool := do
  let t ← whnfR (← inferType e)
  return t.isConstOf ``Int || t.isAppOf ``BitVec

def asInt (e : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType e)
  if t.isAppOf ``BitVec then toInteger (← mkAppM ``BitVec.toNat #[e]) else toInteger e

/-- A number, or the length of a list. -/
def size? (x : Expr) : MetaM (Option Expr) := do
  if ← isNumber x then return some x
  if (← whnfR (← inferType x)).isAppOf ``List then return some (← toInteger (← mkAppM ``List.length #[x]))
  return none

/-- The numbers among the inputs and the lengths of the others. -/
def sizes (inputs : Array Expr) : MetaM (Array Expr) := inputs.filterMapM (size? ·)

/-- Facts that may hold before every pass, whatever the rule says. -/
def comparisons (l : Loop) (states : Array Expr) (ps : Array Path) : MetaM (Array Expr) := do
  let next := ps.filter (isOutcome ·.outcome "next")
  let mut out := #[]
  let mut moving := #[]
  for i in [0:states.size] do
    -- Most loops keep something, such as the length of a slice they range over.
    if next.all fun p => (l.after p)[i]! == states[i]! then
      out := out.push (← mkEq states[i]! l.init[i]!)
    else if let some s ← size? states[i]! then
      moving := moving.push (s, (← size? l.init[i]!).getD l.init[i]!)
  let mut others ← sizes l.inputs
  for e in l.init ++ (ps.map fun p => p.conds.push p.outcome).flatten do
    for c in argsFirst e #[] do
      if (number? c).isSome && !others.contains c then others := others.push c
  for h : i in [0:moving.size] do
    let (s, start) := moving[i]
    let type ← inferType s
    let mut against := others
    for x in #[start] ++ (moving[i+1:].toArray.map (·.1)) do
      unless against.contains x do against := against.push x
    for x in against do
      unless ← isDefEq (← inferType x) type do continue
      out := (out.push (← mkAppM ``LE.le #[s, x])).push (← mkAppM ``LE.le #[x, s])
      if (number? x).isSome then continue
      out := (out.push (← mkAppM ``LT.lt #[s, x])).push (← mkAppM ``LT.lt #[x, s])
      if type.isConstOf ``Int then
        for (a, b) in [(s, x), (x, s)] do
          out := out.push (← mkAppM ``LE.le #[a, ← mkAppM ``HAdd.hAdd #[b, toExpr (1 : Int)]])
    for (t, start') in moving[i+1:] do
      let sum ← mkAppM ``HAdd.hAdd #[← asInt s, ← asInt t]
      let first ← mkAppM ``HAdd.hAdd #[← asInt start, ← asInt start']
      out := (out.push (← mkAppM ``LE.le #[sum, first])).push (← mkAppM ``LE.le #[first, sum])
  return out

partial def conjuncts (e : Expr) : Array Expr :=
  match e.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => #[e]

/-- Facts that would make the rule true where it leaves the loop: its result,
the result once the loop ends, and the result for the elements before it. -/
def results (l : Loop) (states : Array Expr) (ps : Array Path) : MetaM (Array Expr) := do
  let mut out := #[]
  for p in ps do
    unless isOutcome p.outcome "done" do continue
    for q in conjuncts (← p.needs) do
      if q.isConstOf ``True then continue
      unless q.isConstOf ``False do out := out.push q
      -- The first condition is usually that the loop has ended.
      for conds in [p.conds, p.conds[1:].toArray] do
        let r ← conds.foldrM (mkArrow · ·) q
        unless r.isConstOf ``False || out.contains r do out := out.push r
      for i in l.inputs do
        unless (← inferType i).isConstOf ``Int do continue
        for s in states do
          if (← inferType s).isConstOf ``Int then
            out := (out.push (← mkArrow (← mkAppM ``LT.lt #[i, s]) q)).push (← mkArrow (← mkAppM ``LE.le #[i, s]) q)
  return out

/-- Natural numbers that may get smaller on every pass. -/
def measures (l : Loop) (states : Array Expr) : MetaM (Array Expr) := do
  let ends ← (← sizes l.inputs).mapM asInt
  let vars ← (← states.filterM isNumber).mapM asInt
  let mut out := #[]
  for s in vars do
    for t in ends ++ vars do
      unless t == s do out := out.push (← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[t, s]])
    out := out.push (← mkAppM ``Int.toNat #[s])
  return out

/-! ### Searching -/

def keep (xs : Array Expr) (ok : Array Bool) : Array Expr :=
  (xs.zip ok).filterMap fun (x, b) => if b then some x else none

/-- The guesses that hold at the start and that every pass keeps, given facts
`known` to hold before every pass. -/
def inductive_ (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (known guesses : Array Expr) :
    TacticM (Array Expr) := do
  let into (values : Array Expr) (e : Expr) := e.replaceFVars states values
  let mut left := keep guesses (← follow hard #[] #[] (guesses.map (into l.init)))
  repeat
    let before := left
    for p in ps do
      if isOutcome p.outcome "next" then
        left := keep left (← follow hard states (known ++ before ++ p.conds) (left.map (into (l.after p))))
    if left.size == before.size then break
  return left

/-- Leave out facts that linear arithmetic gets from the others. -/
def prune (facts : Array Expr) : TacticM (Array Expr) := do
  let mut out := facts
  for f in facts.reverse do
    let rest := out.filter (· != f)
    if ← closes (← rest.foldrM (mkArrow · ·) f) (← `(tactic| (intros; omega))) 5000 then out := rest
  return out

def decreasing? (l : Loop) (hard : Bool) (states : Array Expr) (ps : Array Path) (facts : Array Expr) :
    TacticM (Option Expr) := do
  let ms ← measures l states
  let mut ok := ms.map fun _ => true
  for p in ps do
    if isOutcome p.outcome "next" then
      let goals ← ms.mapM fun m => mkAppM ``LT.lt #[m.replaceFVars states (l.after p), m]
      ok := ok.zipWith (· && ·) (← follow hard states (facts ++ p.conds) goals)
  return (keep ms ok)[0]?

/-- What a proof needs, as functions of the loop variables. -/
structure Search where
  hard : Bool
  paths : Array Path
  facts : Array Expr
  measure? : Option Expr
  deriving Inhabited

def start (l : Loop) (hard : Bool) : TacticM Search := withMainContext <| l.withStates fun states => do
  let ps ← feasible states (paths (l.step.beta states))
  let facts ← prune (← inductive_ l hard states ps #[] (← comparisons l states ps))
  let m? ← decreasing? l hard states ps facts
  let abs (e : Expr) : TacticM Expr := mkLambdaFVars states e
  return ⟨hard, ← ps.mapM fun p => return ⟨← p.conds.mapM abs, ← abs p.outcome⟩, ← facts.mapM abs, ← m?.mapM abs⟩

/-- Conditions about only the inputs that decide the result. Proving each case
by itself keeps them out of the facts about the loop. -/
def cases (l : Loop) (s : Search) : TacticM (Array Expr) := withMainContext <| l.withStates fun states => do
  let mut out := #[]
  for p in s.paths do
    let p := p.at states
    if isOutcome p.outcome "done" && !(← p.needs).isConstOf ``True then
      for c in p.conds do
        let c := c.not?.getD c
        unless out.contains c || states.any (c.containsFVar ·.fvarId!) do out := out.push c
  return out

/-- Finish the search in one case. The result is an invariant and a measure. -/
def finish (l : Loop) (s : Search) : TacticM (Expr × Expr) := withMainContext <| l.withStates fun states => do
  let onInputs (c : Expr) := !states.any (c.containsFVar ·.fvarId!)
  let ps ← feasible states (s.paths.map (·.at states)) onInputs
  let known := s.facts.map (·.beta states)
  let facts := known ++ (← prune (← inductive_ l s.hard states ps known (← results l states ps)))
  for p in ps do
    unless isOutcome p.outcome "next" do
      let q ← p.needs
      unless q.isConstOf ``True || (← follow s.hard states (facts ++ p.conds) #[q])[0]! do throwError "no invariant"
  let some m ← (match s.measure? with
    | some m => pure (some (m.beta states))
    | none => decreasing? l s.hard states ps facts) | throwError "no measure"
  let all := facts.pop.foldr mkAnd (facts.back?.getD (mkConst ``True))
  return (← mkLambdaFVars states all, ← mkLambdaFVars states m)

/-! ### Proving -/

theorem of_ite {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (yes : c → p a) (no : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

/-- Follow every path through one pass. -/
partial def walk (g : MVarId) : TacticM Unit := do
  let target ← instantiateMVars (← g.getType)
  if let (``ite, #[α, c, dec, a, b]) := target.appArg!.getAppFnArgs then
    let gs ← g.apply (mkAppN (mkConst ``of_ite) #[α, target.appFn!, c, dec, a, b])
    for g in gs do walk (← g.intro1P).2
  else
    setGoals [g]
    evalTactic (← `(tactic| first
      | (exfalso; omega)
      | ((simp only [$(mkIdent `VergoLoop.Good):ident]) <;> loop_facts <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))
    unless (← getUnsolvedGoals).isEmpty do throwError "open goals"

def proveCase (l : Loop) (s : Search) (names : Array Name) : TacticM Unit := do
  let (inv, m) ← finish l s
  let g ← getMainGoal
  let (pass, first) ← withMainContext do
    let finishes ← realizeGlobalConstNoOverload (mkIdent `VergoLoop.finishes)
    let proof := mkAppN (mkConst finishes) (l.inputs ++ #[inv, m])
    let .forallE _ passType _ _ ← whnf (← inferType proof) | throwError "no loop"
    let pass ← mkFreshExprSyntheticOpaqueMVar passType
    let first ← mkFreshExprSyntheticOpaqueMVar (mkAppN inv l.init).headBeta
    g.assign (mkAppN proof (#[pass] ++ l.init ++ #[first]))
    return (pass.mvarId!, first.mvarId!)
  setGoals [first]
  evalTactic (← `(tactic| (loop_facts <;> (repeat' apply And.intro) <;> (try intros) <;> loop_close)))
  let (_, pass) ← pass.intros
  let type ← pass.withContext do Core.betaReduce (← expand (names.push `step) (← instantiateMVars (← pass.getType)))
  walk (← pass.change type)

/-- Prove that a loop ends and returns true. `slots` is how many variables it
has, and `names` are the generated definitions. -/
def loop (hard : Bool) (slots : Nat) (names : Array Name) : TacticM Unit := do
  let l ← loopOf slots names
  let s ← start l hard
  for c in ← cases l s do
    let c ← withMainContext (Term.exprToSyntax c)
    evalTactic (← `(tactic| all_goals (by_cases h : $c <;> try (exfalso; omega))))
  for g in ← getGoals do
    setGoals [g]
    proveCase l s names
  setGoals []

elab "loop_rule " hard:("hard ")? slots:num names:ident* : tactic =>
  do loop hard.isSome slots.getNat (← names.mapM fun n => realizeGlobalConstNoOverload n)

end RuleLoop
