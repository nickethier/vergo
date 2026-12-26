import Model
import Target
import PartialStep
import SortKey

open SortKey (keys)

open M4.PartialStep (Bounded)

def Contract : Prop :=
  ∀ (xs : List Nat) (lo hi : Nat), xs.length < Target.intLimit →
    lo < hi → hi ≤ xs.length → Bounded (keys xs) lo hi →
    ∃ (flag : Bool) (result : List Nat),
      implementation xs lo hi = some (flag, result) ∧
      result.length = xs.length ∧
      (flag = true → (((keys result).drop lo).take (hi - lo)).Pairwise (· ≤ ·)) ∧
      result.Perm xs ∧ result.take lo = xs.take lo ∧ result.drop hi = xs.drop hi ∧
      Bounded (keys result) lo hi
