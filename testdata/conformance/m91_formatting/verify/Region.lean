import Model

-- Region panics exactly when the name is empty.
def Contract : Prop :=
  ∀ name : List (BitVec 8), implementation name = if name = [] then .panic else .done name
