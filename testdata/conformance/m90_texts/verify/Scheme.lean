import Model

-- The scheme ends at the first "://", whose bytes are 58 47 47. Without one, the
-- scheme is the whole string.
def Contract : Prop :=
  ∀ s : List (BitVec 8), s.length < 2147483648 → ∃ scheme rest found,
    implementation s = .done (scheme, rest, found) ∧ ¬ [58, 47, 47] <:+: scheme ∧
      (if found then scheme ++ [58, 47, 47] ++ rest = s else scheme = s ∧ rest = [])
