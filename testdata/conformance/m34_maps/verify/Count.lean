import Model

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) key fuel, xs.length < 2^31 →
    implementation xs key fuel =
      if fuel ≤ xs.length then .exhausted
      else .done (BitVec.ofNat 16 (xs.count key))
