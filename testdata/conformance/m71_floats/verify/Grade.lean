import Model

-- 0 and -0 are the same case. Each constant is the float32 nearest to it.
def Contract : Prop :=
  ∀ r : BitVec 32, implementation r =
    if r = 0 ∨ r = 0x80000000 then 1 else if r = 0x3dcccccd then 2 else if r = 1 then 3 else 4
