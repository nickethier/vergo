import Model

-- On distinct objects the source is preserved and replaces the destination.
-- Self-copy preserves the single object. Nil dereferences panic.
def Contract : Prop :=
  (∀ a b x y, a ≠ 0 → b ≠ 0 → a ≠ b → implementation a b x y = .done (x, x)) ∧
  (∀ a x y, a ≠ 0 → implementation a a x y = .done (x, x)) ∧
  (∀ b x y, implementation 0 b x y = .panic) ∧
  (∀ a x y, implementation a 0 x y = .panic)
