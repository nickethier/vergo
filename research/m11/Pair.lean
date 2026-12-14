import Model

def Contract : Prop :=
  ∀ (x : Int) (y : BitVec 16) (z : Bool), implementation x y z = (x, y, z)
