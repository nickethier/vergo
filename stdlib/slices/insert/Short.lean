import Model
import Target

-- When a rule calls slices.Insert, Vergo puts its own shorter code in the place of
-- Go's. This says that the shorter code gives what Insert.lean proves about Go's
-- code: the elements of s before i, those of v, and the rest of s, or a panic if i
-- is not a place in s.
def Contract : Prop :=
  ∀ (s v : List (BitVec 64)) (i : Int), s.length + v.length < Target.intLimit →
    implementation s i v =
      if 0 ≤ i ∧ i ≤ s.length then .done (s.take i.toNat ++ v ++ s.drop i.toNat) else .panic
