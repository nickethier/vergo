import Contract

-- Lean runs the model on all 256 inputs.
set_option maxRecDepth 100000 in
theorem proved : Contract := by
  intro n
  refine ⟨8, ?_⟩
  revert n
  decide
