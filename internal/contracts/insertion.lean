import Model
import Target
import InsertionStep
import InsertionFuel

-- Go evaluates lo + 1 before checking for an empty interval.
def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo ≤ hi → hi ≤ xs.length → lo + 1 < Target.intLimit →
    ∃ result, implementation xs lo hi = some result ∧
      result.length = xs.length ∧
      ((result.drop lo).take (hi - lo)).Pairwise (· ≤ ·) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
