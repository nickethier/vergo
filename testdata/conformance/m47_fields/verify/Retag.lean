import Model

-- Only the copy changes. The caller's label is a separate value in Go.
def Contract : Prop :=
  ∀ (a : GoRecords.Label) (i : Int) (x : BitVec 8),
    implementation a i x =
      if h : 0 ≤ i ∧ i.toNat < 2 then .done { a with f_tag := a.f_tag.set i.toNat x }
      else .panic
