import Model

def Contract : Prop :=
  ∀ a b c order, implementation a b c order = (a + b + c) % 256
