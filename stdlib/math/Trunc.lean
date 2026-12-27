import Model
import FloatWhole
import FloatArith

-- Go's code returns what Vergo's own definition says, which rules about math.Trunc
-- use. That is x without its fraction, with the sign of x. An infinity and a NaN
-- stay as they are.
def Contract : Prop :=
  ∀ x : BitVec 64, implementation x = .done (Vergo.Float64.trunc x) ∧
    FloatWhole.Rounds (fun v => v.tdiv FloatWhole.one) x (Vergo.Float64.trunc x)
