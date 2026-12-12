import Model
import Target

def Contract : Prop :=
  ∀ (lo hi : Nat), lo ≤ hi → hi < Target.intLimit →
    implementation lo hi = some (lo + (hi-lo)/2)
