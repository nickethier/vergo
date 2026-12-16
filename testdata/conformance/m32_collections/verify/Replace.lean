import Model

def Contract : Prop :=
  ∀ (a : Vector Int 2) (i : Int) (v : Int),
    if 0 ≤ i ∧ i < 2 then
      ∃ b, implementation a i v = .done (a, b) ∧
        ∀ j : Fin 2, b[j.val] = if i.toNat = j.val then v else a[j.val]
    else implementation a i v = .panic
