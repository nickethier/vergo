import Model

-- The last text pushed comes back first. A long text pops the other one too, and
-- then there is nothing left to pop.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)),
    ((s.length : Int) ≤ 2 → implementation s = .done (s, true, 1)) ∧
    (2 < (s.length : Int) → implementation s = .done (s, false, 0))
