import Model
import Target
import SortKey
import StableSort

open SortKey (keys)

-- Merges two neighbouring blocks that are in order. Elements with the same key
-- keep their order.
def Contract : Prop :=
  ∀ (xs : List Nat) (a m b : Nat), 2 * xs.length < Target.intLimit →
    a < m → m < b → b ≤ xs.length →
    (((keys xs).drop a).take (m - a)).Pairwise (· ≤ ·) →
    (((keys xs).drop m).take (b - m)).Pairwise (· ≤ ·) →
    ∃ result, implementation xs a m b = some result ∧
      (((keys result).drop a).take (b - a)).Pairwise (· ≤ ·) ∧
      StableSort.Stable result xs ∧ result.take a = xs.take a ∧ result.drop b = xs.drop b
