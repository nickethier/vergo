import Model

-- When the quotient is not negative, the result is never above it. 0.3 has only
-- 2 whole steps of 0.1, because the quotient is less than 3. -3.5 goes down to -4.
def Contract : Prop :=
  (∀ distance step, let steps := Vergo.Float64.div distance step
    Vergo.Float64.le 0 steps → steps.toNat < 2 ^ 63 → Vergo.Float64.le (implementation distance step) steps) ∧
  implementation 0x3fd3333333333333 0x3fb999999999999a = 0x4000000000000000 ∧
  implementation 0xc01c000000000000 0x4000000000000000 = 0xc010000000000000
