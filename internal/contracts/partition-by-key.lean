import Model
import Target
import Partition
import Ordinary
import SortKey

open SortKey (keys)

open M4.Partition (read swap)
open M4.Ordinary (Ready)

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi pivot : Nat), xs.length < Target.intLimit →
    lo ≤ pivot → pivot < hi → hi ≤ xs.length →
    ∃ (mid : Nat) (flag : Bool) (result : List Nat),
      implementation xs lo hi pivot = some ((mid : Int), flag, result) ∧
      lo ≤ mid ∧ mid < hi ∧ result.length = xs.length ∧
      read (keys result) mid = read (keys xs) pivot ∧
      (∀ k, lo ≤ k → k < mid → read (keys result) k < read (keys xs) pivot) ∧
      (∀ k, mid < k → k < hi → read (keys xs) pivot ≤ read (keys result) k) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi ∧
      (flag = true ↔ Ready (swap (keys xs) lo pivot) lo hi (read (keys xs) pivot)) ∧
      (flag = true → keys result = swap (swap (keys xs) lo pivot) mid lo)
