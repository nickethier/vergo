namespace Vergo

-- Go range consumes one byte on malformed input, including truncation.
private def decodeBytes (xs : List (BitVec 8)) : Nat × Nat :=
  let a := xs[0]?.map BitVec.toNat |>.getD 0
  let b := xs[1]?.map BitVec.toNat |>.getD 0
  let c := xs[2]?.map BitVec.toNat |>.getD 0
  let d := xs[3]?.map BitVec.toNat |>.getD 0
  let cont := fun v : Nat => 128 ≤ v ∧ v < 192
  if xs.isEmpty then (65533, 0)
  else if a < 128 then (a, 1)
  else if 194 ≤ a ∧ a < 224 ∧ cont b then ((a % 32) * 64 + b % 64, 2)
  else if 224 ≤ a ∧ a < 240 ∧ cont b ∧ cont c ∧
      (a ≠ 224 ∨ b ≥ 160) ∧ (a ≠ 237 ∨ b < 160) then
    ((a % 16) * 4096 + (b % 64) * 64 + c % 64, 3)
  else if 240 ≤ a ∧ a ≤ 244 ∧ cont b ∧ cont c ∧ cont d ∧
      (a ≠ 240 ∨ b ≥ 144) ∧ (a ≠ 244 ∨ b < 144) then
    ((a % 8) * 262144 + (b % 64) * 4096 + (c % 64) * 64 + d % 64, 4)
  else (65533, 1)

def runeAt (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then 65533 else (decodeBytes (xs.drop i.toNat)).1

def nextOffset (xs : List (BitVec 8)) (i : Int) : Int :=
  if i < 0 then i else i + (decodeBytes (xs.drop i.toNat)).2

end Vergo
