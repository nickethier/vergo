import Model

open GoRecords

def increment (m : BoolCounts) : BoolCounts :=
  { m with f_HasTrue := true, f_TrueCount := (if m.f_HasTrue then m.f_TrueCount else 0) + 1 }

def count : Nat → BoolCounts → BoolCounts
  | 0, m => m
  | n+1, m => count n (increment m)

def Contract : Prop :=
  ∀ a b (x y : BoolCounts) n fuel,
    implementation a b x y n fuel =
      if fuel = 0 then .exhausted
      else if a = 0 ∧ n > 0 then .panic x y
      else if fuel ≤ n.toNat then .exhausted
      else
        let final := count n.toNat x
        .done final (if a ≠ 0 ∧ a = b then final else y)
