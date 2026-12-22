import Model

-- The result is true when Validate returns a non-nil error.
def Contract : Prop :=
  ∀ w, implementation w = false ↔ w.f_Low ≤ w.f_High
