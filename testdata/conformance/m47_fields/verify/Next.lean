import Model

-- A Go string is shorter than indexLimit. Nothing keeps pos non-negative, so
-- the contract includes the panic.
def Contract : Prop :=
  ∀ (l : GoRecords.Lexer), l.f_input.length < indexLimit →
    implementation l =
      if h : 0 ≤ l.f_pos ∧ l.f_pos.toNat < l.f_input.length then
        .done (l.f_input[l.f_pos.toNat], { l with f_pos := l.f_pos + 1 })
      else if l.f_pos < 0 then .panic
      else .done (0, l)
