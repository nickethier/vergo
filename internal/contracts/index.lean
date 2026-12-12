import Model
import Target

def Contract : Prop :=
  ∀ (xs : List Nat) (key : Nat), xs.length < Target.intLimit →
    (implementation xs [] key = .done (-1) ∧ (∀ j : Fin xs.length, xs[j.val] ≠ key)) ∨
    (∃ i : Fin xs.length, implementation xs [] key = .done (Int.ofNat i.val) ∧
      xs[i.val] = key ∧ (∀ j : Fin xs.length, j.val < i.val → xs[j.val] ≠ key))
