import Model
import Target

def Contract : Prop :=
  ∀ xs : List Nat, xs.length < Target.intLimit →
    implementation xs [] = .done (if xs.Pairwise (· ≤ ·) then 1 else 0)
