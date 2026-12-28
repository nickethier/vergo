import Model

-- The texts none, next, double and miss. Two of them have a function.
def names : List (List (BitVec 8)) :=
  [[110, 111, 110, 101], [110, 101, 120, 116], [100, 111, 117, 98, 108, 101], [109, 105, 115, 115], []]
def numbers : List Int := [-20, -3, 0, 1, 7, 1000]

def Contract : Prop :=
  ∀ name ∈ names, ∀ x ∈ numbers, implementation name x =
    if name = [110, 101, 120, 116] then .done (x + 1)
    else if name = [100, 111, 117, 98, 108, 101] then .done (2 * x)
    else .panic
