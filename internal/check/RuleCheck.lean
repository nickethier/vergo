import Lean
import Contract

/-! Advisory look at a proved rule. This never decides whether a proof passes. -/

namespace VergoRuleCheck
open Lean Meta Elab Term

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Constants from the generated Model that carry Go behavior. Types, shared
support and target constants do not. An unfamiliar name counts as code, so a
rule is never reported by mistake. -/
def isCode (env : Environment) (n : Name) : Bool :=
  let last := n.componentsRev.head!.toString
  if moduleOf env n != `Model || n.isInternal || [`Vergo, `GoRecords, `Storage].contains n.getRoot ||
      last.startsWith "inst" || ["indexLimit", "storageLimit"].contains last then false
  else match env.find? n with
    | some (.defnInfo d) => !d.type.getForallBody.isSort
    | some (.opaqueInfo _) | some (.thmInfo _) => true
    | _ => false

/-- Set for a rule written in Go, whose body is the root of the Model. -/
def ruleInGo : Bool := false

/-- The definitions that belong to the rule. -/
def isRule (env : Environment) (n : Name) : Bool :=
  moduleOf env n == `Contract ||
    ruleInGo && moduleOf env n == `Model && n.getPrefix.isAnonymous &&
      (n == `implementation || n.toString.startsWith "block")

/-- Unfold the rule's own definitions but none of the code it checks. -/
def inline (env : Environment) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const n _ := e.getAppFn | return .continue
    if !isRule env n then return .continue
    match ← unfoldDefinition? e with
    | some e => return .visit e.headBeta
    | none => return .continue)

def verdict : TermElabM String := do
  let env ← getEnv
  let rule ← inline env (mkConst `Contract.Contract)
  let used := rule.getUsedConstants
  -- A recursive definition can hide a reference to the code.
  if used.any fun n => isRule env n && (env.find? n matches some (.defnInfo _) | some (.opaqueInfo _) | some (.thmInfo _)) then
    return "unknown"
  let code := used.filter (isCode env)
  if code.isEmpty then return "ignores_code"
  let mut fns := #[]
  for n in code do
    let info ← getConstInfo n
    if (info matches .thmInfo _) || !info.levelParams.isEmpty then return "unknown"
    fns := fns.push (n.componentsRev.head!, fun (_ : Array Expr) => pure (f := TermElabM) info.type)
  -- Try to prove the rule for arbitrary functions in place of the code.
  withLocalDeclsD fns fun xs => do
    let goal := rule.replace fun
      | .const n _ => (code.idxOf? n).map (xs[·]!)
      | _ => none
    let proves (tac : Syntax) : TermElabM Bool := do
      let saved ← saveState
      try
        let m ← mkFreshExprSyntheticOpaqueMVar goal
        let rest ← Tactic.run m.mvarId! (Tactic.evalTactic tac)
        let proof ← instantiateMVars m
        return rest.isEmpty && !proof.hasSorry && !proof.hasExprMVar
      catch _ => return false
      finally saved.restore
    for tac in #[← `(tactic| (intros; trivial)), ← `(tactic| (intros; simp_all; done)),
        ← `(tactic| (intros; omega)), ← `(tactic| (intros; grind))] do
      if ← Term.withoutErrToSorry (proves tac) then return "always_true"
    return "depends_on_code"

set_option maxHeartbeats 100000 in
run_elab do logInfo m!"vergo-rule: {← verdict}"

end VergoRuleCheck
