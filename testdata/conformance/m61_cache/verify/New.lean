import Model

-- The struct in Lean has no fields for the map, callback, channel, interface and
-- pointer that Go sets.
def Contract : Prop :=
  ∀ (max : Int),
    (implementation max).f_max = max ∧
    (implementation max).f_used = 0 ∧
    (implementation max).f_conf.f_limit = max
