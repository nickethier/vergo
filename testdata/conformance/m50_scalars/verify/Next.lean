import Model

-- Draft is 0, Open is 1 and Closed is 2. Any other number stays as it is.
def Contract : Prop :=
  ∀ s : Int, implementation s = if s = 0 then 1 else if s = 1 then 2 else s
