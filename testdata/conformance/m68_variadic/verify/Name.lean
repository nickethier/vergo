import Model

-- The flag wins over the environment, which wins over the default "main".
def Contract : Prop :=
  ∀ flag env : List (BitVec 8),
    implementation flag env 3 = .done
      (if flag ≠ [] then flag else if env ≠ [] then env else [109, 97, 105, 110])
