import Model

-- The cart holds both items, and the second one is at index 1.
def Contract : Prop :=
  ∀ (a b : GoRecords.Item), implementation a b = .done (2, b.f_Name)
