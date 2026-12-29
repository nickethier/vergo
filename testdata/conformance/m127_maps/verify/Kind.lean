import Model

-- A text of four bytes replaces the number.
def numbers : List Int := [-20, -1, 0, 1, 7, 1000]

def Contract : Prop :=
  ∀ text : Bool, ∀ n ∈ numbers, implementation text n 5 = .done (if text then -4 else n)
