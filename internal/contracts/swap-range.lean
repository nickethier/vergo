import Model
import Target

-- The blocks [a, a+n) and [b, b+n) change places. They do not overlap.
def Contract : Prop :=
  ∀ (xs : List Nat) (a b n : Nat), 2 * xs.length < Target.intLimit →
    a + n ≤ b → b + n ≤ xs.length →
    ∃ result, implementation xs a b n = some result ∧
      result.length = xs.length ∧
      ∀ k, result[k]? =
        if a ≤ k ∧ k < a + n then xs[b + (k - a)]?
        else if b ≤ k ∧ k < b + n then xs[a + (k - b)]?
        else xs[k]?
