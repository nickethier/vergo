import Model

def Contract : Prop :=
  ∀ (n : Int),
    (implementation n).f_limit = (if n < 0 then 10 else n) ∧
    (implementation n).f_name = [97, 108, 108] ∧
    (implementation n).f_bad = decide (n < 0)
