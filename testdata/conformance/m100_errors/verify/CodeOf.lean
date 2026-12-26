import Model

-- Kind 1 is a Code. Any other error, except nil, can wrap one.
def Contract : Prop :=
  ∀ (err : GoRecords.«Error»),
    (err.f_Kind = 0 → implementation err = -1) ∧
    (err.f_Kind = 1 → implementation err = err.f_Code) ∧
    (1 < err.f_Kind → implementation err = if err.f_As_Code then err.f_In_Code else -1)
