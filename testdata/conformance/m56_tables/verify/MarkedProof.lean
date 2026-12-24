import Contract

set_option maxRecDepth 10000 in
theorem proved : Contract := by
  unfold Contract
  decide
