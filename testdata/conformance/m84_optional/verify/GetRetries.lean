import Model

-- The default covers nil settings and settings without a number.
def Contract : Prop :=
  ∀ (s : GoRecords.«SettingsPointer»),
    implementation s =
      if s.f_NonNil ∧ s.f_Value.f_Retries.f_NonNil then s.f_Value.f_Retries.f_Value else 3
