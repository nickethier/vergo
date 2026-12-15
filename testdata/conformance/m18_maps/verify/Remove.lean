import Model

def mapGet (x : GoRecords.BoolCounts) (k : Bool) : BitVec 64 × Bool :=
  if k then (if x.f_HasTrue then (x.f_TrueCount, true) else (0, false))
  else (if x.f_HasFalse then (x.f_FalseCount, true) else (0, false))

def erase (x : GoRecords.BoolCounts) (k : Bool) : GoRecords.BoolCounts :=
  if k then { x with f_HasTrue := false, f_TrueCount := 0 }
  else { x with f_HasFalse := false, f_FalseCount := 0 }

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) k, implementation a b x y k =
    let z := if a = 0 then x else erase x k
    let w := if b ≠ 0 ∧ a = b then z else y
    let r := if b = 0 then (0, false) else mapGet w k
    (r.1, r.2, z, w)
