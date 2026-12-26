import Model

-- ErrGone stays, also inside another error. Otherwise busy wins.
def Contract : Prop :=
  ∀ (err : GoRecords.«Error»),
    implementation err false = err ∧
    (err.f_Kind = 1 ∨ 1 < err.f_Kind ∧ err.f_Is_ErrGone = true → implementation err true = err) ∧
    (err.f_Kind = 0 → (implementation err true).f_Kind = 255)
