import Model

def Contract : Prop :=
  ∀ a b order, implementation a b order = (a + b) % 256
