import Model
import Target
import Search

-- The result is the one that Vergo trusts where CountString is assembly.
-- Search holds that definition, Vergo.countByte. Every string that a Go
-- program can hold is shorter than intLimit.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (c : BitVec 8) (fuel : Nat), s.length < Target.intLimit → s.length < fuel →
    implementation s c fuel = .done (Vergo.countByte s c)
