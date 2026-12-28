import Model

-- The step twice comes before the step extra. With extra, the steps start at 0 and
-- add the number that x was when the step was made.
def numbers : List Int := [-20, -3, 0, 1, 7, 1000]

def fee (x : Int) (twice extra : Bool) : Int :=
  let first := (if extra then 0 else x) + 1
  (if twice then 2 * first else first) + if extra then x else 0

def Contract : Prop :=
  ∀ x ∈ numbers, ∀ twice extra : Bool, implementation x twice extra = fee x twice extra
