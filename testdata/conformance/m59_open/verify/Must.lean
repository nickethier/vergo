import Model

-- Must panics exactly where Open returns an error.
def Contract : Prop :=
  ∀ (balance : Int),
    implementation balance =
      if 0 ≤ balance ∧ balance ≤ 1000 then .done ⟨balance, [109, 117, 115, 116]⟩ else .panic
