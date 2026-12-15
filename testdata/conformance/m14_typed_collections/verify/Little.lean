import Model

def Contract : Prop :=
  ∀ b : List (BitVec 8),
    implementation b = match b with
      | first :: second :: _ => .done (second ++ first)
      | _ => .panic
