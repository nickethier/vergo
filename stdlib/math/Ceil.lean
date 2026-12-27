import Model
import FloatStep

-- Go's code returns what Vergo's own definition says, which rules about math.Ceil
-- use. That is the smallest whole number that is not below x, with the sign of x.
-- In Lean, v / one rounds down. An infinity and a NaN stay as they are.
def Contract : Prop :=
  ∀ x : BitVec 64, implementation x = .done (Vergo.Float64.ceil x) ∧
    FloatWhole.Rounds (fun v => -(-v / FloatWhole.one)) x (Vergo.Float64.ceil x)
