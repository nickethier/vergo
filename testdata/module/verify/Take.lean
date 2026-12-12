import Model

def Contract : Prop := ∀ (q : GoRecords.Quota) (n : BitVec 64),
  if n > q.f_Remaining then implementation q n = (q, false)
  else implementation q n = (⟨q.f_Remaining - n⟩, true)
