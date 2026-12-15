import Model

def Contract : Prop :=
  ∀ (a : Vector (BitVec 8) 4) (i : Int) (v : BitVec 8),
    if 0 ≤ i ∧ i < 4 then
      ∃ b, implementation a i v = .done (a, b) ∧
        ∀ j : Fin 4, b[j.val] = if i.toNat = j.val then v else a[j.val]
    else implementation a i v = .panic
