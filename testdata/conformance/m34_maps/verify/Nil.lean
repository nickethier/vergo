import Model

def Contract : Prop :=
  ∀ k write, implementation k write = if write then .panic else .done (0, false)
