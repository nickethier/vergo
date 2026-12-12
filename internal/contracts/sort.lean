import Model
import Target

-- Public slices.Sort on []uint64. The 2 * xs.length < Target.intLimit bound
-- is inherited from heapSortOrdered / siftDownOrdered's 2*root+1 index guard
-- and holds for every allocatable 8-byte-element []uint64 slice on 32/64-bit Go.
def Contract : Prop :=
  ∀ xs : List Nat, 2 * xs.length < Target.intLimit →
    ∃ result, implementation xs = some result ∧
      result.length = xs.length ∧ result.Pairwise (· ≤ ·) ∧ result.Perm xs
