import Model

def Contract : Prop :=
  ∀ (a b : BitVec 64) (pointer : Bool),
    implementation a b pointer = if pointer then false else decide (a = b)
