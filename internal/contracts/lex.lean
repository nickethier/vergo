import Model

def Contract : Prop :=
  ∀ xs ys : List Nat, xs.length < 9223372036854775808 → ys.length < 9223372036854775808 →
    implementation xs ys = .done (if xs < ys then -1 else if ys < xs then 1 else 0)
