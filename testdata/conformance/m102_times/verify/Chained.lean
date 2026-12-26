import Model

-- Each call counts one more run of its own job. What the jobs point to does not
-- matter.
def Contract : Prop :=
  ∀ (runs : Int), 0 ≤ runs → runs < 1000000 → implementation runs = runs + 3
