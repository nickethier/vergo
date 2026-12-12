import Model
import Target
import Partition
import BitsLen

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo ≤ hi → hi ≤ xs.length →
    ∃ result, implementation xs lo hi = some result ∧
      result.length = xs.length ∧ result.Perm xs ∧
      result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
