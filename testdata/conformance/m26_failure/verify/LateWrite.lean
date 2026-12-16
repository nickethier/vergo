import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) key,
    implementation a b x y key =
      if !key then .done (x, if a ≠ 0 ∧ a = b then x else y)
      else if a = 0 then .panic (x, y)
      else
        let old := if x.f_HasTrue then x.f_TrueCount else 0
        let updated := { x with f_HasTrue := true, f_TrueCount := old + 1 }
        if b = 0 then .panic (updated, y)
        else
          let cleared := { (if a = b then x else y) with f_HasTrue := true, f_TrueCount := 0 }
          .done (if a = b then cleared else updated, cleared)
