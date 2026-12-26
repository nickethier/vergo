import Model

-- Kind 0 is nil, 1 is io.EOF and 2 is ErrGone. Any other error is tried again
-- exactly if it wraps neither.
def Contract : Prop :=
  ∀ (err : GoRecords.«Error»),
    (err.f_Kind ≤ 2 → implementation err = false) ∧
    (2 < err.f_Kind → implementation err = (!err.f_Is_ErrGone && !err.f_Is_EOF))
