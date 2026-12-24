import Model

-- The parts, joined by the separator, make up the whole string, and no part
-- contains the separator.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (sep : BitVec 8) (fuel : Nat), s.length < fuel → s.length < 2147483648 →
    ∃ parts, implementation s sep fuel = .done parts ∧
      [sep].intercalate parts = s ∧ ∀ part ∈ parts, sep ∉ part
