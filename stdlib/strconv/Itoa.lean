import Model
import Target
import DecimalText

/-- The digits of n in ASCII, where 48 is the character 0. -/
def digits (n : Nat) : List (BitVec 8) :=
  if n < 10 then [BitVec.ofNat 8 (48 + n)]
  else digits (n / 10) ++ [BitVec.ofNat 8 (48 + n % 10)]

/-- The decimal text of i. The character 45 is a minus sign. -/
def decimal (i : Int) : List (BitVec 8) :=
  if i < 0 then 45 :: digits i.natAbs else digits i.natAbs

-- The result for every int. Fuel limits the steps that the model may take, so
-- this also says that the function returns, and without a panic.
def Contract : Prop :=
  ∀ i : Int, -(Target.intLimit : Int) ≤ i → i < Target.intLimit →
    ∃ enough, ∀ fuel, enough ≤ fuel → implementation i fuel = .done (decimal i)
