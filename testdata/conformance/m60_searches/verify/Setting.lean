import Model

-- The key ends at the first equals sign. Without one, the key is the whole
-- string.
def Contract : Prop :=
  ∀ s : List (BitVec 8), s.length < 2147483648 → ∃ key value found, implementation s = .done (key, value, found) ∧
    61 ∉ key ∧ (if found then key ++ 61 :: value = s else key = s ∧ value = [])
