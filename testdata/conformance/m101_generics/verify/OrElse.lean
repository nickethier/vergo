import Model

-- OrElse returns the value if there is one, and the other one if not.
def Contract : Prop :=
  ∀ (v other : List (BitVec 8)),
    implementation ⟨v, true⟩ other = v ∧ implementation ⟨v, false⟩ other = other
