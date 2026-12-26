import Model

-- GetText returns the text of a message that holds one. It panics only on a nil
-- *Text inside the interface.
def Contract : Prop :=
  ∀ (m : GoRecords.«MessagePointer»),
    let body := m.f_Value.f_Body
    (m.f_NonNil = false → implementation m = .done []) ∧
    (body.f_Kind ≠ 1 → implementation m = .done []) ∧
    (m.f_NonNil = true → body.f_Kind = 1 → body.f_TextPointer.f_NonNil = true →
      implementation m = .done body.f_TextPointer.f_Value.f_S) ∧
    (implementation m = .panic →
      m.f_NonNil = true ∧ body.f_Kind = 1 ∧ body.f_TextPointer.f_NonNil = false)
