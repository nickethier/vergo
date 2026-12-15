import Model

-- Truncation toward zero. Balanced residues include minimum int64 / -1.
def Contract : Prop :=
  ∀ x y : Int, implementation x y =
    if y = 0 then .panic
    else .done ((x.tdiv y).bmod (2^64), (x.tmod y).bmod (2^64))
