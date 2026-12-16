import Model

def Contract : Prop :=
  ∀ (a b : Vector (BitVec 16) 2),
    implementation a b = .done (a[0] * b[0] + a[1] * b[1])
