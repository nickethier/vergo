import Model

-- Each iteration visits the outer header once and the inner header three
-- times. One last visit exits the outer loop.
def Contract : Prop :=
  ∀ (n : BitVec 8) (x : BitVec 64) (fuel : Nat),
    implementation n x fuel =
      if fuel ≤ 4 * n.toNat then .exhausted else .done (x + BitVec.ofNat 64 (2 * n.toNat))
