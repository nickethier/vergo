import Model

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) (reverse : Bool),
    implementation xs reverse = match xs with
      | a :: b :: _ => .done (if reverse then decide (b < a) else decide (a < b))
      | _ => .panic
