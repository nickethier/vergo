import Model

def Contract : Prop :=
  ∀ boxed : Bool, implementation boxed = if boxed then .done 0 else .panic
