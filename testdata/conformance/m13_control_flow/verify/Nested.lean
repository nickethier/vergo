import Model

-- The inner loop executes once, then twice. All additions wrap at eight bits.
def Contract : Prop :=
  ∀ (x : BitVec 8) (extra : Nat),
    implementation x (8 + extra) = .done (x + 9)
