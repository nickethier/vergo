import Model
import Target
import SortKey

-- slices.SortFunc on []uint64 with a comparison of the high 32 bits. The low bits
-- can differ in elements that compare as equal, so this covers ties. See
-- stdlib/README.md for why it covers other types and comparisons too.
def Contract : Prop :=
  ∀ xs : List Nat, 2 * xs.length < Target.intLimit →
    ∃ result, implementation xs = some result ∧
      result.length = xs.length ∧ (SortKey.keys result).Pairwise (· ≤ ·) ∧ result.Perm xs
