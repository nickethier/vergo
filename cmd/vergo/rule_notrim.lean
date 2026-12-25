import RuleArithmetic

/- Takes the place of rule_trim.lean for rules that do not call strings.TrimSpace,
   because Lean needs longer to compile that module than to prove most rules. -/
namespace RuleTrim
open Lean Meta Elab Tactic

def trim (s : List (BitVec 8)) : List (BitVec 8) := s

theorem trim_le (s : List (BitVec 8)) : (trim s).length ≤ s.length := Nat.le_refl _

theorem element_le {xs : List (List (BitVec 8))} {m : Int} (h : ∀ x ∈ xs, (x.length : Int) ≤ m) (z : 0 ≤ m) (i : Nat) :
    (((xs[i]?).getD []).length : Int) ≤ m := by
  cases e : xs[i]? with
  | none => exact z
  | some x => exact h x (List.mem_of_getElem? e)

def trimResult? (_ : Name) (_ : Expr) (_ : Array Expr) (_ : Expr → TacticM (Option Expr)) : TacticM (Option (Expr × Expr)) := return none

elab "trim_facts" : tactic => throwError "no result"
elab "trim_start" : tactic => throwError "no result"
elab "trim_rule" : tactic => throwError "no result"

end RuleTrim
