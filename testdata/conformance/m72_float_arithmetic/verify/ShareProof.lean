import Contract

-- When a number differs, decide would print a term that is too deep for Lean.
local macro "calculate" : tactic => `(tactic| first | decide +kernel | fail "another number")

theorem proved : Contract :=
  ⟨fun _ _ h => by rw [implementation, if_pos h], fun _ _ h => by rw [implementation, if_neg h], by calculate⟩
