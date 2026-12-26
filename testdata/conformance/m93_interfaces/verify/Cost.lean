import Model

-- A number costs N, and a value of a type that is not listed costs -1.
def Contract : Prop :=
  ∀ (m : GoRecords.«Message»),
    (m.f_Body.f_Kind = 2 → m.f_Body.f_NumberPointer.f_NonNil = true →
      implementation m = .done m.f_Body.f_NumberPointer.f_Value.f_N) ∧
    (m.f_Body.f_Kind = 0 ∨ 3 < m.f_Body.f_Kind → implementation m = .done (-1))
