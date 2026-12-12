import Model

def Contract : Prop := ∀ x y : Nat, implementation x y = decide (x < y)
