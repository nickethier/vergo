import RuleArithmetic

/- What the proofs about functions of package strings and loops over the
   characters of a string share: how a model reads characters, and how to prove
   facts about a generated model. -/
namespace RuleText
open Lean Meta Elab Tactic RuleArithmetic

abbrev Text := List (BitVec 8)

/-! ### How a model reads characters. It has its own copies of these. -/

def decode (xs : List (BitVec 8)) : Nat × Nat :=
  let a := xs[0]?.map BitVec.toNat |>.getD 0
  let b := xs[1]?.map BitVec.toNat |>.getD 0
  let c := xs[2]?.map BitVec.toNat |>.getD 0
  let d := xs[3]?.map BitVec.toNat |>.getD 0
  let cont := fun v : Nat => 128 ≤ v ∧ v < 192
  if xs.isEmpty then (65533, 0)
  else if a < 128 then (a, 1)
  else if 194 ≤ a ∧ a < 224 ∧ cont b then ((a % 32) * 64 + b % 64, 2)
  else if 224 ≤ a ∧ a < 240 ∧ cont b ∧ cont c ∧
      (a ≠ 224 ∨ b ≥ 160) ∧ (a ≠ 237 ∨ b < 160) then
    ((a % 16) * 4096 + (b % 64) * 64 + c % 64, 3)
  else if 240 ≤ a ∧ a ≤ 244 ∧ cont b ∧ cont c ∧ cont d ∧
      (a ≠ 240 ∨ b ≥ 144) ∧ (a ≠ 244 ∨ b < 144) then
    ((a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64, 4)
  else (65533, 1)

def runeAt (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then 65533 else (decode (xs.drop i.toNat)).1

def nextOffset (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then i else i + (decode (xs.drop i.toNat)).2

theorem decode_ascii (a : BitVec 8) (s : Text) (h : a.toNat < 128) : decode (a :: s) = (a.toNat, 1) := by
  simp [decode, h]

theorem word (c : BitVec 8) : (BitVec.ofNat 32 c.toNat).toInt = c.toNat := by
  have := c.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]; omega

theorem of_ite {α : Type} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (yes : c → p a) (no : ¬ c → p b) : p (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact yes h
  · rw [if_neg h]; exact no h

/-! ### Facts about a generated model -/

def proof (goal : Term) (t : TacticM Syntax) : TacticM (Expr × Expr) := do
  let goal ← instantiateMVars (← Term.withSynthesize <| Term.elabTermEnsuringType goal (mkSort 0))
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let rest ← Tactic.run m.mvarId! (Tactic.withoutRecover do evalTactic (← t))
  unless rest.isEmpty do throwError "open goals for {goal}"
  return (goal, ← instantiateMVars m)

def proveBy (goal : Term) (t : TacticM Syntax) : TacticM Term := do
  let (goal, proof) ← proof goal t
  Term.exprToSyntax (← mkExpectedTypeHint proof goal)

/-! ### Libraries that say what a function returns

A library such as rule_join.lean proves once what a function of package strings
returns. It has a command that adds the theorem `written` to the copy of this
function in a rule's model. The proof of a rule that runs such a function gives
these tactics a meaning. -/

/-- Add what is known about the results of the functions. -/
syntax "library_facts" : tactic
/-- Prove that a function accepts its input. -/
syntax "library_fits" : tactic
/-- Prove a goal about the results. -/
syntax "library_rule" : tactic
/-- Use what the loops of a rule have seen for each element that is mentioned.
rule_loop.lean says how. -/
syntax "seen_facts" : tactic
macro_rules
  | `(tactic| library_facts) => `(tactic| fail "no library")
  | `(tactic| library_fits) => `(tactic| fail "no library")
  | `(tactic| library_rule) => `(tactic| fail "no library")

/-- Theorems that make a result simpler for some inputs, such as a list of
constant length. -/
def simplerResults : Array Name := #[`RulePath.clean_nil, `RuleEscape.escaped_nil, `RuleJoin.join_nil, `RuleJoin.join_one, `RuleJoin.join_two, `RuleJoin.join_split,
  `RuleRepeat.repeats_zero, `RuleRepeat.repeats_one, `RuleRepeat.repeats_two, `RuleRepeat.repeats_three,
  `RuleValid.valid_nil, `RuleValid.toValid_nil,
  `RuleAtoi.number_nil, `RuleAtoi.problem_nil, `atoi_number, `atoi_problem]

/-- Whether a library uses `n` to say what such a function returns, or what it
accepts, if that helps to prove rules. -/
def fromLibrary (n : Name) : Bool := #[`RuleJoin.join, `RuleJoin.Fits, `RuleCase.lower, `RuleCase.upper, `RuleReplace.replace,
  `RuleRepeat.repeats, `RuleRepeat.Fits, `RuleFields.fields, `RulePath.clean, `RulePath.Fits,
  `RuleEscape.escaped, `RuleUnescape.unescaped, `RuleUnescape.badEscape, `RuleUnescape.escapeError,
  `RuleValid.valid, `RuleValid.lastRune, `RuleValid.toValid, `RuleValid.Fits,
  `RuleAtoi.number, `RuleAtoi.problem].contains n

/-- Whether `n` makes a list of texts about which more is known than its length. -/
def knownList (n : Name) : Bool := #[`RuleSplit.pieces, `RuleFields.fields].contains n

/-- Theorems about how long a result is, or what else is always known about it. -/
def resultSizes : Array (Name × Name) := #[(`RuleCase.lower, `RuleCase.lower_size), (`RuleCase.upper, `RuleCase.upper_size), (`RuleFields.fields, `RuleFields.fields_size),
  (`RuleDuration.duration, `RuleDuration.duration_known), (`RuleEscape.escaped, `RuleEscape.escaped_size), (`RuleUnescape.unescaped, `RuleUnescape.unescaped_size),
  (`RuleValid.lastRune, `RuleValid.last_known), (`RuleValid.toValid, `RuleValid.toValid_short),
  (`RuleAtoi.number, `RuleAtoi.atoi_known)]

/-- For what a function accepts, a theorem that says what is in a list that it
does not accept, and where. The library then also proves the theorem `refuses`,
which says that the function panics. -/
def refusals : Array (Name × Name) := #[(`RuleCase.Fits, `RuleCase.refused)]

/-- Run commands that show that the function `n` is the one that a library knows.
If one of them fails, the proof of the rule has to follow the function itself. -/
def linkFunction (commands : Array Syntax) : Command.CommandElabM Unit := do
  let saved ← get
  try
    Command.withScope (fun s => { s with opts := ((Elab.async.set s.opts false).setNat `maxHeartbeats 400000).setNat `maxRecDepth 20000 }) do
      for c in commands do
        Command.elabCommand c
        if (← get).messages.hasErrors then throwError "another function"
  catch _ => set saved

/-- The names of definitions in the model `n`. -/
def idents (n : Name) (parts : Array String) : Array Ident := parts.map fun p => mkIdent (`_root_ ++ n ++ p.toName)

end RuleText
