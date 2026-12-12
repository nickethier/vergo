import Model
import Target

def Contract : Prop :=
  ∀ (backing : List Nat) (lo hi : Nat), backing.length < Target.intLimit →
    lo ≤ hi → hi ≤ backing.length →
    ∃ result, implementation backing lo hi = some result ∧
      result.length = backing.length ∧
      result.take lo = backing.take lo ∧
      result.drop hi = backing.drop hi ∧
      (result.drop lo).take (hi - lo) = ((backing.drop lo).take (hi - lo)).reverse ∧
      result.Perm backing
