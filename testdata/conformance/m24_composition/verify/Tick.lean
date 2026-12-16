import Model

def countAt (x : GoRecords.BoolCounts) (key : Bool) : BitVec 64 :=
  if key then (if x.f_HasTrue then x.f_TrueCount else 0)
  else (if x.f_HasFalse then x.f_FalseCount else 0)

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) key enabled,
    implementation a b x y key enabled =
      if a = 0 then (if enabled then .panic else .done (0, x, y))
      else
        let old := countAt x key
        let updated := if !enabled then x
          else if key then { x with f_HasTrue := true, f_TrueCount := old + 1 }
          else { x with f_HasFalse := true, f_FalseCount := old + 1 }
        .done (old, updated, if a = b then updated else y)
