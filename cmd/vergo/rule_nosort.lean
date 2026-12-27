import RuleArithmetic

/- Takes the place of rule_sort.lean for rules that do not call a sort function
   of Go, so that their proofs do not look for sorted lists. -/
namespace RuleSort
open Lean Meta Elab Tactic

/-- Whether the rule sorts something. -/
def sorting : Bool := false

structure Sorted where
  list : Expr
  original : Expr

def sorted? (_ : Expr) : Option Sorted := none
def keysOf? (_ : Expr) : Option Expr := none
def about (_ : Sorted) : TacticM (Array Expr) := return #[]
def named : MetaM (Array (Expr × Expr)) := return #[]
def useNames (e : Expr) : MetaM Expr := return e
def withNames (_ : Array Expr) (use : TacticM Expr) : TacticM Expr := use
def forgetLists (g : MVarId) : MetaM MVarId := return g

elab "sort_start" : tactic => throwError "no sorted list"
elab "sort_facts" : tactic => throwError "no sorted list"
elab "sort_members" : tactic => throwError "no sorted list"
elab "sort_places" : tactic => throwError "no sorted list"

end RuleSort
