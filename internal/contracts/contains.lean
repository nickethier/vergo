import Model

def Contract : Prop :=
  ∀ (xs : List Nat) (key : Nat), xs.length < 9223372036854775808 →
    implementation xs [] key = .done (if key ∈ xs then 1 else 0)
