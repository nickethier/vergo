import Model

def Contract : Prop :=
  ∀ grow (x : Window), x.data.length + x.data.length < storageLimit →
    implementation grow x = some ⟨x.data ++ x.data,
      if x.data.isEmpty then [] else
        List.replicate (grow x.data.length (x.data.length + x.data.length)) 0, 0, 0⟩
