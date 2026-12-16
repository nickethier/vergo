import Model

def Contract : Prop :=
  ∀ (n : BitVec 64) (pointer : Bool),
    implementation n pointer = if pointer then 1 else n
