import Model

def Contract : Prop :=
  ∀ k n fuel, implementation k n fuel =
    if fuel ≤ n.toNat then .exhausted
    else .done (if k = [255] then BitVec.ofNat 16 n.toNat else 0)
