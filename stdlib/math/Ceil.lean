import Model
import FloatStep

-- The smallest whole number that is not below x, with the sign of x. In Lean,
-- v / one rounds down. An infinity and a NaN stay as they are.
def Contract : Prop :=
  ∀ x : BitVec 64, ∃ r, implementation x = .done r ∧
    FloatWhole.Rounds (fun v => -(-v / FloatWhole.one)) x r
