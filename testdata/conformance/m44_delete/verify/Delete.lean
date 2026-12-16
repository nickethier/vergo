import Model

def Contract : Prop :=
  ∀ grow (x low high : Window), x.data.length < storageLimit →
    implementation grow x low high =
      if low.data.length ≤ high.data.length ∧ high.data.length ≤ x.data.length then
        some ⟨x.data.take low.data.length ++ x.data.drop high.data.length,
              List.replicate (high.data.length - low.data.length) 0, 0, 0⟩
      else none
