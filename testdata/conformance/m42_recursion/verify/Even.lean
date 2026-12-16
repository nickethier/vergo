import Model

def Contract : Prop :=
  ∀ (n : BitVec 8) (fuel : Nat),
    implementation n fuel =
      if fuel ≤ n.toNat then .exhausted else .done (decide (n.toNat % 2 = 0))
