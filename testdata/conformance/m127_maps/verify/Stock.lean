import Model

-- Both additions reach one row, or each its own.
def numbers : List Int := [-20, -1, 0, 1, 7, 1000]

def Contract : Prop :=
  ∀ same : Bool, ∀ n ∈ numbers,
    implementation same n 5 = if same then .done (n + 1) 1 else .done n 2
