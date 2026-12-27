import Model
import Target
import PdqSortLemmas
import SortKey

open SortKey (keys)

-- A nonempty window may use its predecessor as a lower bound.
def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi limit : Nat), 2 * xs.length < Target.intLimit →
    lo ≤ hi → hi ≤ xs.length → limit < Target.intLimit →
    (0 < lo → ∀ k, lo ≤ k → k < hi → Vergo.read (keys xs) (lo - 1) ≤ Vergo.read (keys xs) k) →
    ∃ result, implementation xs lo hi limit = some result ∧
      result.length = xs.length ∧
      (((keys result).drop lo).take (hi - lo)).Pairwise (· ≤ ·) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
