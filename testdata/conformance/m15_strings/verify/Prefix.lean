import Model

def Contract : Prop :=
  ∀ s p, implementation s p = .done (decide (List.IsPrefix p s))
