import Model

def Contract : Prop :=
  (∀ order, implementation order order = true) ∧
  ∃ first second, implementation first second = false
