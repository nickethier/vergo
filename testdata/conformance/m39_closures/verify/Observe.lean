import Model

def Contract : Prop :=
  ∀ a b step,
    let shared := a + step + 1
    implementation a b step = (shared, b + 2 + 1, shared + step)
