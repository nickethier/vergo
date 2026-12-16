import Model

def Contract : Prop :=
  ∀ a b, implementation a b = true ↔ List.Lex (· < ·) a b
