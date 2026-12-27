import Model
import Target
import InsertionStep
import InsertionFuel
import SortKey
import StableSort

open SortKey (keys)

-- Like insertion-by-key, and elements with the same key keep their order.
def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo ≤ hi → hi ≤ xs.length → lo + 1 < Target.intLimit →
    ∃ result, implementation xs lo hi = some result ∧
      (((keys result).drop lo).take (hi - lo)).Pairwise (· ≤ ·) ∧
      StableSort.Stable result xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
