import Contract

-- When a number differs, decide would print a term that is too deep for Lean.
local macro "calculate" : tactic => `(tactic| first | decide +kernel | fail "another number")

theorem proved : Contract := ⟨by calculate, by calculate, by calculate, by calculate⟩
