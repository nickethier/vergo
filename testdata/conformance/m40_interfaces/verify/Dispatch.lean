import Model

def Contract : Prop :=
  ∀ (n : BitVec 64) (pointer : Bool),
    implementation n pointer = if pointer then n + 1 else n
