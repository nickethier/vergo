import Lean
import Contract

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Run a proof attempt with its own time limit, and turn running out of time
into an ordinary failure so that the next attempt can start. -/
elab "attempt " t:tacticSeq : tactic => do
  let saved ← Lean.Elab.Tactic.saveState
  try
    Lean.withCurrHeartbeats <| Lean.tryCatchRuntimeEx
      (Lean.Elab.Tactic.evalTactic t)
      (fun _ => throwError "attempt failed")
  catch e =>
    saved.restore
    throw e

theorem div_bounds {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a.tdiv b ∧ a.tdiv b ≤ a :=
  ⟨Int.tdiv_nonneg ha hb, Int.tdiv_le_self _ ha⟩

partial def subterms (e : Lean.Expr) (out : Array Lean.Expr) : Array Lean.Expr :=
  let out := out.push e
  match e with
  | .app f a => subterms a (subterms f out)
  | .lam _ t b _ | .forallE _ t b _ => subterms b (subterms t out)
  | .mdata _ b | .proj _ _ b => subterms b out
  | _ => out

open Lean Meta Elab Tactic in
/-- Lean's linear arithmetic treats `x * y` and `x.tdiv y` as unknown numbers.
For every product of natural numbers in the goal or a hypothesis, find a number
from the goal that bounds `y` and add `x * y ≤ x * bound`, which is linear. For
a quotient of nonnegative numbers, add that it lies between 0 and `x`. -/
elab "bound_terms" : tactic => withMainContext do
  let mut terms := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← instantiateMVars d.type
      if ← isProp t then terms := terms.push t
  let mut products : Array (Expr × Expr) := #[]
  let mut quotients : Array (Expr × Expr) := #[]
  let mut bounds : Array Nat := #[]
  for t in terms do
    for e in subterms t #[] do
      match e.getAppFnArgs with
      | (``HMul.hMul, #[.const ``Nat _, _, _, _, x, y]) =>
        for (x, y) in [(x, y), (y, x)] do
          if y.nat?.isNone && x.nat?.isNone && !y.hasLooseBVars && !x.hasLooseBVars &&
              !products.contains (x, y) && products.size < 8 then
            products := products.push (x, y)
      | (``Int.tdiv, #[x, y]) =>
        if !y.hasLooseBVars && !x.hasLooseBVars && !quotients.contains (x, y) then
          quotients := quotients.push (x, y)
      | _ => if let some n := e.nat? <|> e.int?.bind (·.toNat?) then
          if n < 1000000 && !bounds.contains n && bounds.size < 12 then bounds := bounds.push n
  for (x, y) in products do
    for n in bounds.qsort (· < ·) do
      let saved ← saveState
      try
        let xs ← PrettyPrinter.delab x
        let ys ← PrettyPrinter.delab y
        let b := Syntax.mkNumLit (toString n)
        evalTactic (← `(tactic| have := Nat.mul_le_mul_left $xs (show $ys ≤ $b by omega)))
        break
      catch _ => saved.restore
  for (x, y) in quotients do
    let saved ← saveState
    try
      let xs ← PrettyPrinter.delab x
      let ys ← PrettyPrinter.delab y
      evalTactic (← `(tactic| have := @div_bounds $xs $ys (by omega) (by omega)))
    catch _ => saved.restore

grind_pattern div_bounds => a.tdiv b

attribute [local grind =] BitVec.toInt_ofInt Int.bmod
attribute [local grind] Nat.and_le_left Nat.and_le_right Nat.shiftRight_le

OUTCOME
set_option maxHeartbeats 400000

theorem proved : Contract := by
  unfold Contract
  intros
  try simp only [DEFINITIONS]
  first
  | attempt (grind; done)
  | attempt (
      (repeat' split) <;> first
        | rfl
        | bv_omega
        | (simp_all <;> bv_omega)
        | (simp_all [BitVec.toInt_ofInt, Int.bmod] <;> bound_terms <;> omega)
        | (simp_all <;> bound_terms <;> omega)
        | grind)
  | attempt (simp_all <;> grind; done)
  | fail "vergo: no automatic proof"
