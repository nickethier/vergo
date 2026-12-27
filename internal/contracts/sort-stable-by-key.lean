import Model
import Target
import SortKey

-- slices.SortStableFunc on []uint64 with a comparison of the high 32 bits. For
-- every key, the elements that have it are the same before and after, in the same
-- order. See stdlib/README.md for why this covers other types and comparisons too.
-- The bound on the length holds for every []uint64 that fits in memory.
def Contract : Prop :=
  ∀ xs : List Nat, 4 * xs.length < Target.intLimit →
    ∃ result, implementation xs = some result ∧
      result.length = xs.length ∧ (SortKey.keys result).Pairwise (· ≤ ·) ∧ result.Perm xs ∧
      ∀ k, result.filter (SortKey.key · == k) = xs.filter (SortKey.key · == k)
