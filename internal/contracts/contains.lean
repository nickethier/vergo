import Model
import Target

def Contract : Prop :=
  ∀ (xs : List Nat) (key : Nat), xs.length < Target.intLimit →
    implementation xs [] key = .done (if key ∈ xs then 1 else 0)
