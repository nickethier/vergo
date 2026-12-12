import Model

def Contract : Prop :=
  ∀ x y z : BitVec 64, implementation x y z = (x, z + y, z - y)
