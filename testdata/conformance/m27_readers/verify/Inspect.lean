import Model

def countAt (x : GoRecords.BoolCounts) (key : Bool) : BitVec 64 :=
  if key then (if x.f_HasTrue then x.f_TrueCount else 0)
  else (if x.f_HasFalse then x.f_FalseCount else 0)

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) key enabled,
    implementation a b x y key enabled =
      if a = 0 ∧ enabled then .panic
      else
        let updated := if !enabled then x
          else if key then { x with f_HasTrue := true, f_TrueCount := 7 }
          else { x with f_HasFalse := true, f_FalseCount := 7 }
        let observer := if a ≠ 0 ∧ a = b then updated else y
        .done ((if b = 0 then 0 else countAt observer key), updated, observer)
