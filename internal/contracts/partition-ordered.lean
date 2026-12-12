import Model
import Target
import Partition
import Ordinary

open M4.Partition (read swap)
open M4.Ordinary (Ready)

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi pivot : Nat), xs.length < Target.intLimit →
    lo ≤ pivot → pivot < hi → hi ≤ xs.length →
    ∃ (mid : Nat) (flag : Bool) (result : List Nat),
      implementation xs lo hi pivot = some ((mid : Int), flag, result) ∧
      lo ≤ mid ∧ mid < hi ∧ result.length = xs.length ∧
      read result mid = read xs pivot ∧
      (∀ k, lo ≤ k → k < mid → read result k < read xs pivot) ∧
      (∀ k, mid < k → k < hi → read xs pivot ≤ read result k) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi ∧
      (flag = true ↔ Ready (swap xs lo pivot) lo hi (read xs pivot)) ∧
      (flag = true → result = swap (swap xs lo pivot) mid lo)
