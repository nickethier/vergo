import Model
import Target

-- The result is the one that Vergo trusts where strings.Compare is assembly: -1, 0
-- or 1 in the order of the operators < and ==. This is the model of that function,
-- word for word. For lists of bytes, < is Lean's own lexicographic order. Every
-- string that a Go program can hold is shorter than intLimit.
def Contract : Prop :=
  ∀ (a b : List (BitVec 8)) (fuel : Nat), a.length < Target.intLimit → b.length < Target.intLimit → a.length < fuel →
    implementation a b fuel = .done (if a < b then (-1) else (if b < a then 1 else 0))
