import Model
import Target
import SortKey

open SortKey (keys)

-- The window bound makes siftDownOrdered's `2*root + 1` overflow guard explicit
-- at this boundary. Every real []uint64 slice on 32- and 64-bit targets satisfies it.
def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo ≤ hi → hi ≤ xs.length → 2 * (hi - lo) < Target.intLimit →
    ∃ result, implementation xs lo hi = some result ∧
      result.length = xs.length ∧
      (((keys result).drop lo).take (hi - lo)).Pairwise (· ≤ ·) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
