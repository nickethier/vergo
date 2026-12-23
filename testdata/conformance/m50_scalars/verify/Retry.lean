import Model

def Contract : Prop :=
  ∀ j : GoRecords.Job, implementation j = true ↔ (j.f_State = 0 ∨ j.f_State = 1) ∧ j.f_Tries < 3
