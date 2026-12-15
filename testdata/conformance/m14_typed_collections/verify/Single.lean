import Model

def Contract : Prop :=
  ∀ v : BitVec 8, implementation v = .done #v[0, 0, v, 0]
