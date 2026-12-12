import Model

def Contract : Prop :=
  ∀ xs : List Nat, xs.length < 9223372036854775808 →
    implementation xs [] = .done (if xs.Pairwise (· ≤ ·) then 1 else 0)
