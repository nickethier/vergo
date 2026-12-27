import Model

-- The text is everything after the kind.
def Contract : Prop :=
  implementation [] = .done (0, [], true) ∧
  ∀ (kind : BitVec 8) (text : List (BitVec 8)), text.length < 2 ^ 31 - 1 →
    implementation (kind :: text) = .done (kind, text, false)
