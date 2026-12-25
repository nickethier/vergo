import Model

-- Class sees the types of the values that Classes passes to it.
def Contract : Prop :=
  ∀ (n : Int) (s : List (BitVec 8)) (f : Bool), implementation n s f = 119
