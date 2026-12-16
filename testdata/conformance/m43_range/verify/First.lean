import Model

def Contract : Prop :=
  implementation false = false ∧ implementation true = true ∧
  ¬ ∃ key, ∀ order, implementation order = key
