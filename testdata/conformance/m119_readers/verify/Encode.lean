import Model

-- Kind 1 is a bool and kind 2 a byte. Every other value gives an error.
def Contract : Prop :=
  ∀ (v : GoRecords.«Any»),
    (v.f_Kind = 1 → implementation v = (if v.f_Bool then 1 else 0, false)) ∧
    (v.f_Kind = 2 → implementation v = (v.f_Uint8, false)) ∧
    (v.f_Kind ≠ 1 → v.f_Kind ≠ 2 → implementation v = (0, true))
