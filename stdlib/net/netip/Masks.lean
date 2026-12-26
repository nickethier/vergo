import Model
import Target
import IPv6Mask

-- IPv6 bit zero is the most significant bit of the packed address.
def Contract : Prop :=
  ∀ n : Int, -(Target.intLimit : Int) ≤ n → n < Target.intLimit →
    if 0 ≤ n ∧ n ≤ 128 then
      match implementation n with
      | .done m => ∀ i : Nat, i < 128 →
          (m.f_hi ++ m.f_lo).getMsbD i = decide (i < n.toNat)
      | .panic => False
    else implementation n = .panic
