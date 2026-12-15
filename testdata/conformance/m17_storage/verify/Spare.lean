import Model

def Contract : Prop :=
  ∀ grow (x : Window), implementation grow x = some ⟨x.spare, [], 1, x.data.length⟩
