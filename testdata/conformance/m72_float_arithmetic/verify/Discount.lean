import Model

-- The product and the difference are rounded separately. A rate of 1 leaves
-- nothing, and 10% off 0.1 is 0.09.
def Contract : Prop :=
  (∀ price rate, implementation price rate = Vergo.Float64.sub price (Vergo.Float64.mul price rate)) ∧
  implementation 0x3ff0000000000000 0x3ff0000000000000 = 0 ∧
  implementation 0x3fb999999999999a 0x3fb999999999999a = 0x3fb70a3d70a3d70a
