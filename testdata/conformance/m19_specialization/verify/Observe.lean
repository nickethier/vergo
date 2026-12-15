import Model

def mapGet (x : GoRecords.BoolCounts) (k : Bool) : BitVec 64 × Bool :=
  if k then (if x.f_HasTrue then (x.f_TrueCount, true) else (0, false))
  else (if x.f_HasFalse then (x.f_FalseCount, true) else (0, false))

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) k, implementation a b x y k =
    let r := if a = 0 then (0, false) else mapGet x k
    (r.1, r.2, x, if a ≠ 0 ∧ a = b then x else y)
