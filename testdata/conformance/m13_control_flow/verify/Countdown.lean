import Model

-- Every smaller budget runs out. Every sufficient budget returns the same sum.
def Contract : Prop :=
  ∀ (n : BitVec 32) (x : BitVec 64) (fuel : Nat),
    implementation n x fuel =
      if fuel ≤ n.toNat then .exhausted else .done (x + BitVec.ofNat 64 n.toNat)
