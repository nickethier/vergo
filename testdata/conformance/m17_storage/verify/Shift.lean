import Model

def Contract : Prop :=
  ∀ grow (x : Window), x.data.length + 1 < storageLimit →
    implementation grow x = some ⟨x.data.headD 0 :: x.data, [], 0, 0⟩
