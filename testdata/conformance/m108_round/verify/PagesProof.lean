import Contract

-- When a number differs, decide would print a term that is too deep for Lean.
local macro "calculate" : tactic => `(tactic| first | decide +kernel | fail "another number")

private theorem all : ∀ items < 41, ∀ size < 13, 0 < size →
    implementation (items : Nat) (size : Nat) = .done (((items + size - 1) / size : Nat) : Int) := by calculate

theorem proved : Contract := by
  intro items hi size hs positive
  refine ⟨_, all items hi size hs positive, ?_⟩
  have whole := Nat.div_add_mod (items + size - 1) size
  have rest := Nat.mod_lt (items + size - 1) positive
  rw [Nat.mul_comm] at whole
  omega
