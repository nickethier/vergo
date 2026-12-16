import Model

def Contract : Prop :=
  ∀ grow (x : Window), 1 + x.data.length < storageLimit →
    implementation grow x = some ⟨[0, if x.data.length ≤ 1 then x.data.headD 0 else 0], [0], 0, 1⟩
