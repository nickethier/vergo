import Model

-- For a number between ordered limits, the result is in range. A NaN is
-- returned with the same bits.
def Contract : Prop :=
  ∀ x lo hi : BitVec 64,
    (Vergo.Float64.isNaN x → implementation x lo hi = x) ∧
    (¬ Vergo.Float64.isNaN x → Vergo.Float64.le lo hi →
      Vergo.Float64.le lo (implementation x lo hi) ∧ Vergo.Float64.le (implementation x lo hi) hi)
