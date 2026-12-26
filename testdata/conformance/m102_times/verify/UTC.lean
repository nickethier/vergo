import Model

-- UTC drops the monotonic clock reading, which the top bit of wall announces. A time
-- without one stays as it is.
def Contract : Prop :=
  ∀ (q : GoRecords.«Query»),
    (implementation q).f_wall &&& 0x8000000000000000#64 = 0#64 ∧
    (q.f_Now.f_wall &&& 0x8000000000000000#64 = 0#64 → implementation q = q.f_Now)
