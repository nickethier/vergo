import Model
import Target
import TextSearch

-- The result is the one that Vergo trusts where Go searches in assembly.
-- TextSearch holds that definition, Vergo.indexText. Every string that a Go
-- program can hold is shorter than intLimit. The text can have any length.
-- Two turns of a loop for each byte are always enough.
def Contract : Prop :=
  ∀ (s substr : List (BitVec 8)) (fuel : Nat), s.length < Target.intLimit → 2 * s.length + 1 < fuel →
    implementation s substr fuel = .done (Vergo.indexText s substr)
