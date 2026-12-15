import Model

-- The first back edge skips index 1. Two steps are insufficient to observe the exit.
def Contract : Prop :=
  ∀ (x : BitVec 64) (extra : Nat),
    implementation x 2 = .exhausted ∧
    implementation x (3 + extra) = .done (x + 7)
