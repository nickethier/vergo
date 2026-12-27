import Model
import FloatStep

-- Go's code returns what Vergo's own definition says, which rules about math.Floor
-- use. That is the largest whole number that is not above x, with the sign of x.
-- In Lean, v / one rounds down. An infinity and a NaN stay as they are.
def Contract : Prop :=
  ∀ x : BitVec 64, implementation x = .done (Vergo.Float64.floor x) ∧
    FloatWhole.Rounds (fun v => v / FloatWhole.one) x (Vergo.Float64.floor x)
