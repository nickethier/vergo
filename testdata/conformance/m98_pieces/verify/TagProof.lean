import Contract

theorem proved : Contract := by
  intro name n
  have first (b) : Callee0.implementation b 171 = b ++ [194, 171] := rfl
  have last (b) : Callee0.implementation b 187 = b ++ [194, 187] := rfl
  simp [implementation, first, last]
