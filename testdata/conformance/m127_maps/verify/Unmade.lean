import Model

-- A write to a row that nobody made panics.
def Contract : Prop :=
  ∀ made : Bool, implementation made 5 = if made then .done 1 else .panic
