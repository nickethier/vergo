import Model
import Target
import Partition

open M4.Partition (read)

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi pivot : Nat), xs.length < Target.intLimit →
    lo ≤ pivot → pivot < hi → hi ≤ xs.length →
    (∀ k, lo ≤ k → k < hi → read xs pivot ≤ read xs k) →
    ∃ (split : Nat) (result : List Nat),
      implementation xs lo hi pivot = some ((split : Int), result) ∧
      lo < split ∧ split ≤ hi ∧ result.length = xs.length ∧
      (∀ k, lo ≤ k → k < split → read result k = read xs pivot) ∧
      (∀ k, split ≤ k → k < hi → read xs pivot < read result k) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi
