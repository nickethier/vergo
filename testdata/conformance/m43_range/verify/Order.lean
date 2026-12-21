import Model

def orders : List Nat := [27, 30, 39, 45, 54, 57]

def Contract : Prop :=
  (∀ order, implementation order ∈ orders) ∧
  (∀ seq ∈ orders, ∃ order, implementation order = seq) ∧
  ¬ ∃ key, ∀ order, implementation order / 16 = key
