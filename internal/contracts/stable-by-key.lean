import Model
import Target
import SortKey
import StableSort

-- The code adds up to three times the length to an int.
def Contract : Prop :=
  ∀ xs : List Nat, 4 * xs.length < Target.intLimit →
    ∃ result, implementation xs xs.length = some result ∧
      (SortKey.keys result).Pairwise (· ≤ ·) ∧ StableSort.Stable result xs
