import Model

-- The model of an error only says whether it is not nil.
def Contract : Prop := ∀ text, implementation text = true
