import Model

-- The first extra argument is the size. Without one the size is 16.
def Contract : Prop :=
  ∀ (name : List (BitVec 8)) (ns : List Int),
    implementation name ns = .done (name, ns.headD 16)
