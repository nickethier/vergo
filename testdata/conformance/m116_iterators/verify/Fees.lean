import Model

-- The fee without a function is left out. The name of the others counts as often as
-- their positions say: 0 * 5 + 2 * 0 + 3 * 5.
def Contract : Prop :=
  ∀ x k : Int, 0 ≤ x → x ≤ 1000 → -1000 ≤ k → k ≤ 1000 →
    implementation x k = x * max k 0 + x + 15
