import Model
import Target
import Heap
import SortKey

open SortKey (keys)

open M4.Heap (Below HeapAt)

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi first : Nat), xs.length < Target.intLimit →
    lo ≤ hi → first + hi ≤ xs.length → 2 * hi < Target.intLimit →
    Below (keys xs) lo hi first →
    ∃ result, implementation xs lo hi first = some result ∧
      result.length = xs.length ∧ result.Perm xs ∧
      result.take (first + lo) = xs.take (first + lo) ∧
      result.drop (first + hi) = xs.drop (first + hi) ∧
      HeapAt (keys result) lo hi first
