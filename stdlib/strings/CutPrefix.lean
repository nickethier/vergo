import Model

def Contract : Prop :=
  ∀ s p, implementation s p = .done
    (if p.length ≤ s.length ∧ s.take p.length = p then (s.drop p.length, true) else (s, false))
