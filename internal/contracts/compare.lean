import Model

def Contract : Prop := ∀ x y : Nat, implementation x y = (if x < y then -1 else if x > y then 1 else 0)
