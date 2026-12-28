import Model

-- The cursor keeps its first error. Kind 0 is no error.
def Contract : Prop :=
  (∀ (a b : BitVec 8) (rest : List (BitVec 8)), rest.length < 2 ^ 31 - 2 →
    ∃ err, implementation (a :: b :: rest) = .done (a + b, err) ∧ err.f_Kind = 0) ∧
  (∀ (a : BitVec 8), ∃ err, implementation [a] = .done (a, err) ∧ err.f_Kind ≠ 0)
