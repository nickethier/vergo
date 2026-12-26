import Model

-- The characters « and » have two bytes each. A space comes before the number.
def Contract : Prop :=
  ∀ (name : List (BitVec 8)) (n : Int),
    implementation name n = [194, 171] ++ name ++ [32] ++ Vergo.decimal n ++ [194, 187]
