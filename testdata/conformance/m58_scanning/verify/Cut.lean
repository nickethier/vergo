import Model

-- The two parts make up the whole string. The first has no comma, and the
-- second is empty or starts with one.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), s.length < fuel → s.length < 2147483648 →
    ∃ field rest, implementation s fuel = .done field rest ∧ field ++ rest = s ∧
      44 ∉ field ∧ (rest = [] ∨ rest.head? = some 44)
