import Model

def Contract : Prop :=
  ∀ a b, (implementation a b).take a.length = a ∧
         (implementation a b).drop a.length = b ∧
         (implementation a b).length = a.length + b.length
