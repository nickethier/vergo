import Model
import Target

def Contract : Prop :=
  ∀ s p, s.length < Target.intLimit → implementation s p = .done
    (if p.length ≤ s.length ∧ s.drop (s.length - p.length) = p
     then (s.take (s.length - p.length), true) else (s, false))
