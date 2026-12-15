import Model

def Contract : Prop :=
  ∀ xs : List Nat, implementation xs = some (xs.length : Int)
