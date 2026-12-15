import Model

def Contract : Prop :=
  ∀ (b : List (BitVec 16)) (i : Int),
    implementation b i =
      if h : 0 ≤ i ∧ i.toNat < b.length then .done b[i.toNat] else .panic
