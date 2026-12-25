import Model

-- The option replaces a negative limit by 0. The bytes spell "local".
def Contract : Prop :=
  ∀ n : Int, implementation n = (if n < 0 then 0 else n, [108, 111, 99, 97, 108])
