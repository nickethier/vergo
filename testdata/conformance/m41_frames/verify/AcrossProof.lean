import Contract

theorem proved : Contract := by
  intro before n fail
  cases fail <;> simp [implementation, Nat.mod_add_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
