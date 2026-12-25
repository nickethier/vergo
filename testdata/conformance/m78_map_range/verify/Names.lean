import Model

-- The result has the keys of the map once each, in the order of its list.
def Contract : Prop :=
  ∀ s, s.length < 2 ^ 31 → ∃ fuel, implementation s fuel = .done (s.map Prod.fst).eraseDups
