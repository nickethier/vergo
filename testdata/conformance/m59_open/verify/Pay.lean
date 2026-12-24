import Model

-- Pay moves n when both accounts open, and an error leaves the first alone.
def Contract : Prop :=
  ∀ (source target n : Int),
    implementation source target n =
      if ¬ (0 ≤ source ∧ source ≤ 1000) then (-1, -1)
      else if ¬ (0 ≤ target ∧ target ≤ 1000) then (source, -1)
      else if 0 < n ∧ n ≤ source then (source - n, target + n)
      else (source, target)
