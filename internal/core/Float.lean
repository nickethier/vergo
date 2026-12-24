/- Floating-point values are the bits that Go stores, so -0 and 0 are different
   values and so are two NaNs. Only the comparisons below give the bits a
   meaning. They follow IEEE 754: a NaN is not equal to, less than or greater
   than anything, and -0 equals 0. Nothing here uses Lean's own Float, which
   proofs cannot look into. -/
namespace Vergo.Float

/-- n is not a number. inf is infinity, and sign is the value of the sign bit. -/
def isNaN (sign inf n : Nat) : Prop := inf < n % sign

/-- Orders all numbers. It is 0 for 0 and -0, and grows with the number. -/
def rank (sign n : Nat) : Int := if n < sign then (n : Int) else (sign : Int) - (n : Int)

def lt (sign inf m n : Nat) : Prop := ¬ isNaN sign inf m ∧ ¬ isNaN sign inf n ∧ rank sign m < rank sign n
def le (sign inf m n : Nat) : Prop := ¬ isNaN sign inf m ∧ ¬ isNaN sign inf n ∧ rank sign m ≤ rank sign n
def eq (sign inf m n : Nat) : Prop := ¬ isNaN sign inf m ∧ ¬ isNaN sign inf n ∧ rank sign m = rank sign n

instance (sign inf n : Nat) : Decidable (isNaN sign inf n) := inferInstanceAs (Decidable (_ < _))
instance (sign inf m n : Nat) : Decidable (lt sign inf m n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (sign inf m n : Nat) : Decidable (le sign inf m n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (sign inf m n : Nat) : Decidable (eq sign inf m n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Vergo.Float

namespace Vergo.Float64

def isNaN (a : BitVec 64) : Prop := Float.isNaN 9223372036854775808 9218868437227405312 a.toNat
def lt (a b : BitVec 64) : Prop := Float.lt 9223372036854775808 9218868437227405312 a.toNat b.toNat
def le (a b : BitVec 64) : Prop := Float.le 9223372036854775808 9218868437227405312 a.toNat b.toNat
def eq (a b : BitVec 64) : Prop := Float.eq 9223372036854775808 9218868437227405312 a.toNat b.toNat
/-- Flips the sign, also of 0 and NaN. Adding the sign bit drops the carry.
    It comes first because Lean's kernel counts down from a literal that comes
    second, which runs out of stack. -/
def neg (a : BitVec 64) : BitVec 64 := 9223372036854775808 + a

instance (a : BitVec 64) : Decidable (isNaN a) := inferInstanceAs (Decidable (Float.isNaN ..))
instance (a b : BitVec 64) : Decidable (lt a b) := inferInstanceAs (Decidable (Float.lt ..))
instance (a b : BitVec 64) : Decidable (le a b) := inferInstanceAs (Decidable (Float.le ..))
instance (a b : BitVec 64) : Decidable (eq a b) := inferInstanceAs (Decidable (Float.eq ..))

end Vergo.Float64

namespace Vergo.Float32

def isNaN (a : BitVec 32) : Prop := Float.isNaN 2147483648 2139095040 a.toNat
def lt (a b : BitVec 32) : Prop := Float.lt 2147483648 2139095040 a.toNat b.toNat
def le (a b : BitVec 32) : Prop := Float.le 2147483648 2139095040 a.toNat b.toNat
def eq (a b : BitVec 32) : Prop := Float.eq 2147483648 2139095040 a.toNat b.toNat
/-- Flips the sign, also of 0 and NaN. Adding the sign bit drops the carry.
    It comes first because Lean's kernel counts down from a literal that comes
    second, which runs out of stack. -/
def neg (a : BitVec 32) : BitVec 32 := 2147483648 + a

instance (a : BitVec 32) : Decidable (isNaN a) := inferInstanceAs (Decidable (Float.isNaN ..))
instance (a b : BitVec 32) : Decidable (lt a b) := inferInstanceAs (Decidable (Float.lt ..))
instance (a b : BitVec 32) : Decidable (le a b) := inferInstanceAs (Decidable (Float.le ..))
instance (a b : BitVec 32) : Decidable (eq a b) := inferInstanceAs (Decidable (Float.eq ..))

end Vergo.Float32
