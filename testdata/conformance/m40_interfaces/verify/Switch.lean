import Model

def Contract : Prop :=
  ∀ (n : BitVec 64) (boxed pointer : Bool),
    implementation n boxed pointer = if boxed then (if pointer then 2 else n) else 1
