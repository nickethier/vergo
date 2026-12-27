import Model

-- An order goes from New (0) to Paid (1) and from there to Shipped (2). The
-- table has no other steps, also none for numbers that are not a state.
def Contract : Prop :=
  ∀ start stop : Int, implementation start stop = true ↔ start = 0 ∧ stop = 1 ∨ start = 1 ∧ stop = 2
