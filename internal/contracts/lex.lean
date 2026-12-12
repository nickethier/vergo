import Model
import Target

def Contract : Prop :=
  ∀ xs ys : List Nat, xs.length < Target.intLimit → ys.length < Target.intLimit →
    implementation xs ys = .done (if xs < ys then -1 else if ys < xs then 1 else 0)
