import Model

def Contract : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) d,
    implementation a b x y d =
      if a = 0 then .panic (x, y)
      else
        let updated := { x with f_HasTrue := true, f_TrueCount := 1 }
        let peer := if a = b then updated else y
        if d = 0 then .panic (updated, peer)
        else .done (1 / d, updated, peer)
