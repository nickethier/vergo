import Model

def Contract : Prop :=
  ∀ (s : List Int) (i v : Int),
    if 0 ≤ i ∧ i < s.length then
      implementation s i v = .done (v, s.set i.toNat v)
    else implementation s i v = .panic
