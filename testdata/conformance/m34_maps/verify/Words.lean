import Model

def Contract : Prop :=
  ∀ a b n, implementation a b n = (if a = b then n + 1 else n, true)
