import Model

-- Must panics exactly when there is no number.
def Contract : Prop :=
  ∀ (p : GoRecords.«Int64Pointer»),
    implementation p = if p.f_NonNil then .done p.f_Value else .panic
