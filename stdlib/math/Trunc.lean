import Model
import FloatWhole

-- x without its fraction, with the sign of x. An infinity and a NaN stay as they are.
def Contract : Prop :=
  ∀ x : BitVec 64, ∃ r, implementation x = .done r ∧
    FloatWhole.Rounds (fun v => v.tdiv FloatWhole.one) x r
