import Model

-- No element is larger than the result, and the result is an element or the
-- smallest finite number.
def Contract : Prop :=
  ∀ (xs : List (BitVec 64)) (fuel : Nat), xs.length < 2 ^ 31 → xs.length < fuel →
    ∃ r, implementation xs fuel = .done r ∧ (∀ x ∈ xs, ¬ Vergo.Float64.lt r x) ∧
      (r ∈ xs ∨ r = 0xffefffffffffffff)
