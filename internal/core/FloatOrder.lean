/- Go's builtin min and max. A NaN among the operands makes the result a NaN, and
   -0 is less than 0. When Go returns a NaN the model returns one fixed NaN,
   although Go may use other bits. -/
namespace Vergo.Float64
def min (a b : BitVec 64) : BitVec 64 :=
  if isNaN a ∨ isNaN b then 9221120237041090561
  else if lt b a ∨ ¬ lt a b ∧ a.toNat < 9223372036854775808 then b else a
def max (a b : BitVec 64) : BitVec 64 :=
  if isNaN a ∨ isNaN b then 9221120237041090561
  else if lt a b ∨ ¬ lt b a ∧ 9223372036854775808 ≤ a.toNat then b else a
end Vergo.Float64

namespace Vergo.Float32
def min (a b : BitVec 32) : BitVec 32 :=
  if isNaN a ∨ isNaN b then 2143289344
  else if lt b a ∨ ¬ lt a b ∧ a.toNat < 2147483648 then b else a
def max (a b : BitVec 32) : BitVec 32 :=
  if isNaN a ∨ isNaN b then 2143289344
  else if lt a b ∨ ¬ lt b a ∧ 2147483648 ≤ a.toNat then b else a
end Vergo.Float32
