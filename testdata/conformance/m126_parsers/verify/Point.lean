import Model

-- The low byte of X comes first, then its high byte, then Y with its sign.
def Contract : Prop :=
  (∀ (a b y : BitVec 8) (rest : List (BitVec 8)),
    implementation (a :: b :: y :: rest) = .done (⟨b.setWidth 16 <<< 8 ||| a.setWidth 16, y.toInt⟩, false)) ∧
  (∀ (a b : BitVec 8), implementation [a, b] = .done (⟨0, 0⟩, true))
