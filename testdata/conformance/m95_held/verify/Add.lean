import Model

-- Word i/64 gets bit i%64. The other words stay, and an i outside the set panics.
def Contract : Prop :=
  ∀ (words : List (BitVec 64)) (i : BitVec 64), words.length < 2147483648 →
    implementation ⟨words⟩ i = if i.toNat / 64 < words.length
      then .done ⟨words.set (i.toNat / 64) ((words[i.toNat / 64]?).getD 0 ||| (1 : BitVec 64) <<< (i.toNat % 64))⟩
      else .panic
