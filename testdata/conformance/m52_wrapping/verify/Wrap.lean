import Model

-- Wrapping a nil error still makes an error.
def Contract : Prop := ∀ p : Int, implementation p = true
