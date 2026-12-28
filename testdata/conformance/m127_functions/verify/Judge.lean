import Model

-- The rule for large numbers is the last one. The other two can both apply.
def numbers : List Int := [-4, -3, 0, 3, 4, 50, 60, 99, 100, 101, 200]

def judged (x : Int) : Int :=
  if x > 100 then x - 10
  else
    let y := if x % 2 = 0 then 2 * x else x
    if y > 0 then y + 5 else y

def Contract : Prop :=
  ∀ x ∈ numbers, (implementation x).1 = judged x
