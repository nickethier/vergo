import Model

def Contract : Prop :=
  ∀ boxed : Bool, implementation boxed = .done (if boxed then 0 else 7)
