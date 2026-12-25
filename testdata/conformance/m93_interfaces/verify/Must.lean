import Model

-- Must panics exactly when v does not hold an int64.
def Contract : Prop :=
  ∀ (v : GoRecords.«Any»),
    implementation v = if v.f_Kind = 1 then .done v.f_Int64 else .panic
