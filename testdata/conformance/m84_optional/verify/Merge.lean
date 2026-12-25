import Model

-- A field that over sets replaces the one in base. Others stay as they were.
def Contract : Prop :=
  ∀ (base over : GoRecords.«Settings»),
    (implementation base over).f_Wait = base.f_Wait ∧
    (implementation base over).f_Name =
      (if over.f_Name.f_NonNil then over.f_Name else base.f_Name) ∧
    (implementation base over).f_Retries =
      (if over.f_Retries.f_NonNil then over.f_Retries else base.f_Retries) ∧
    (implementation base over).f_Strict =
      (if over.f_Strict.f_NonNil then over.f_Strict else base.f_Strict) ∧
    (implementation base over).f_Limit =
      (if over.f_Limit = 0 then base.f_Limit else over.f_Limit)
