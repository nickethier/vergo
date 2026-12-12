import Model
import Target

def ReversesView : Prop :=
  ∀ (xs : List Nat), xs.length < Target.intLimit →
    ∃ ys, implementation xs = some ys ∧ ys = xs.reverse ∧ ys.length = xs.length ∧
      ∀ before after, onView before xs after = some (before ++ ys ++ after)

def Contract : Prop :=
  ReversesView ∧
    ∀ (backing : List Nat) (lo hi : Nat), backing.length < Target.intLimit →
      lo ≤ hi → hi ≤ backing.length →
      ∃ result, onRange backing lo hi = some result ∧
        result.length = backing.length ∧
        result.take lo = backing.take lo ∧
        result.drop hi = backing.drop hi ∧
        (result.drop lo).take (hi - lo) = ((backing.drop lo).take (hi - lo)).reverse
