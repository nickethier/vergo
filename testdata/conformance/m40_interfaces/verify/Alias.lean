import Model

def Contract : Prop :=
  ∀ (n : BitVec 64) (same : Bool),
    implementation n same = same
