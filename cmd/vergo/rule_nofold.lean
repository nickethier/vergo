import RuleArithmetic

/- Takes the place of rule_fold.lean for rules that do not call strings.EqualFold,
   because Lean needs longer to compile that module than to prove most rules. -/
namespace RuleFold
open Lean Meta Elab Tactic

def folds (_ _ : List (BitVec 8)) : Bool := false

def foldResult? (_ _ : Name) (_ _ : Expr) (_ : Array Expr) : TacticM (Option (Expr × Expr)) := return none

elab "fold_facts" : tactic => throwError "no result"
elab "fold_rule" : tactic => throwError "no result"

end RuleFold
