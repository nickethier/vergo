import Model

-- Or returns the number in v if v holds an int64. Any other value, nil or of a
-- type that the code does not mention, gives other.
def Contract : Prop :=
  ∀ (v : GoRecords.«Any») (other : Int),
    implementation v other = if v.f_Kind = 1 then v.f_Int64 else other
