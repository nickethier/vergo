import Model

def cont (b : BitVec 8) : Bool := decide (128 ≤ b ∧ b ≤ 191)

def payload (b : BitVec 8) := b.extractLsb' 0 6

def firstScalar : List (BitVec 8) → BitVec 32 × Int
  | [] => (0xfffd, 0)
  | a :: rest =>
    if a < 128 then (a.zeroExtend 32, 1)
    else if a < 194 ∨ a > 244 then (0xfffd, 1)
    else match rest with
    | [] => (0xfffd, 1)
    | b :: tail =>
      if !cont b then (0xfffd, 1)
      else if a < 224 then (((a.extractLsb' 0 5) ++ payload b).zeroExtend 32, 2)
      else match tail with
      | [] => (0xfffd, 1)
      | c :: more =>
        if !cont c then (0xfffd, 1)
        else if a < 240 then
          if (a = 224 ∧ b < 160) ∨ (a = 237 ∧ b ≥ 160) then (0xfffd, 1)
          else (((a.extractLsb' 0 4) ++ payload b ++ payload c).zeroExtend 32, 3)
        else match more with
        | [] => (0xfffd, 1)
        | d :: _ =>
          if !cont d || (a == 240 && b < 144) || (a == 244 && b ≥ 144) then (0xfffd, 1)
          else (((a.extractLsb' 0 3) ++ payload b ++ payload c ++ payload d).zeroExtend 32, 4)

def Contract : Prop := ∀ s, implementation s = .done (firstScalar s)
