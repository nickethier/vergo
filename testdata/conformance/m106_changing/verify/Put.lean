import Model

-- An empty cache with room takes the entry. A cache whose map is nil panics, unless
-- it has no room, because then Put does not write.
def Contract : Prop :=
  (∀ mu k v max, 0 < max → implementation ⟨mu, ⟨true, []⟩, max⟩ k v = .done (true, ⟨mu, ⟨true, [(k, v)]⟩, max⟩)) ∧
  (∀ mu k v max, 0 < max → implementation ⟨mu, ⟨false, []⟩, max⟩ k v = .panic) ∧
  (∀ mu made k v max, max ≤ 0 → implementation ⟨mu, ⟨made, []⟩, max⟩ k v = .done (false, ⟨mu, ⟨made, []⟩, max⟩))
