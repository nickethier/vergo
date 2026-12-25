import Model

-- 0 and -0 as the whole give 0. Otherwise the quotient is rounded before the
-- product, so that 1 of 3 is 33.333336.
def Contract : Prop :=
  (∀ part whole, Vergo.Float32.eq whole 0 → implementation part whole = 0) ∧
  (∀ part whole, ¬ Vergo.Float32.eq whole 0 →
    implementation part whole = Vergo.Float32.mul (Vergo.Float32.div part whole) 0x42c80000) ∧
  implementation 0x3f800000 0x40400000 = 0x42055556
