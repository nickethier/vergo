import Model

-- The first byte decides. An empty message gives an error, not a panic.
def Contract : Prop :=
  implementation [] = .done (false, true) ∧
  ∀ (b : BitVec 8) (rest : List (BitVec 8)), implementation (b :: rest) = .done (b != 0, false)
