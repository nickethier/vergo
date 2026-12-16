import Model

def Contract : Prop :=
  ∀ grow (x : Window), x.data.length + 1 < storageLimit →
    implementation grow x = some ⟨x.data, [], 0, 1⟩
