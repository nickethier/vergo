import Model
import IPv6Mask

def pack (u : GoRecords.uint128) : BitVec 128 := u.f_hi ++ u.f_lo

def Contract : Prop :=
  ∀ (u : GoRecords.uint128) (bit : BitVec 8),
    if bit.toNat ≤ 128 then
      match implementation u bit with
      | .done result => ∀ i : Nat, i < 128 →
          (pack result).getMsbD i = if i < bit.toNat then (pack u).getMsbD i else false
      | .panic => False
    else implementation u bit = .panic
