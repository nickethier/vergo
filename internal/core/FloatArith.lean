/- Arithmetic computes the exact result with whole numbers and rounds it once,
   to the nearest number and to an even last bit in a tie. When Go returns a NaN
   the model returns nan, although Go may use other bits.
   In each product with a large constant the constant comes first, because
   Lean's kernel counts down from the second number. -/
namespace Vergo.Float

/-- The numbers with a given sign are the multiples of 2^-unit that have at most
digits+1 significant bits. hidden is 2^digits, the bit that is not stored. -/
structure Format where
  sign : Nat
  inf : Nat
  nan : Nat
  digits : Nat
  hidden : Nat
  unit : Nat

/-- The size of a finite number as a multiple of 2^-unit. n has no sign bit. -/
def size (f : Format) (n : Nat) : Nat :=
  if n / f.hidden ≤ 1 then n else (f.hidden + n % f.hidden) * 2 ^ (n / f.hidden - 1)

/-- Nat.log2, in a form that Lean's kernel can evaluate. -/
def log2 : Nat → Nat → Nat
  | 0, n => if n < 2 then 0 else Nat.log2 n
  | i + 1, n => if 2 ^ 2 ^ i ≤ n then 2 ^ i + log2 i (n / 2 ^ 2 ^ i) else log2 i n

/-- a / d as a whole number. -/
def nearest (a d : Nat) : Nat :=
  if d < 2 * (a % d) ∨ 2 * (a % d) = d ∧ a / d % 2 = 1 then a / d + 1 else a / d

/-- The bits of the number nearest to a / b multiples of 2^-unit. Dropping k
bits leaves digits+1 of them. Too large a result is infinity. -/
def round (f : Format) (a b : Nat) : Nat :=
  let k := log2 12 (a / b) - f.digits
  min f.inf (f.hidden * k + nearest a (b * 2 ^ k))

def value (f : Format) (n : Nat) : Int :=
  if n < f.sign then (size f n : Int) else -(size f (n % f.sign) : Int)

def signs (f : Format) (m n : Nat) : Nat :=
  if m < f.sign ↔ n < f.sign then 0 else f.sign

def add (f : Format) (m n : Nat) : Nat :=
  if f.inf < m % f.sign ∨ f.inf < n % f.sign then f.nan
  else if m % f.sign = f.inf then (if n % f.sign = f.inf ∧ m ≠ n then f.nan else m)
  else if n % f.sign = f.inf then n
  else
    let v := value f m + value f n
    if v = 0 then (if m = f.sign ∧ n = f.sign then f.sign else 0)
    else if 0 < v then round f v.toNat 1
    else f.sign + round f (-v).toNat 1

def mul (f : Format) (m n : Nat) : Nat :=
  if f.inf < m % f.sign ∨ f.inf < n % f.sign then f.nan
  else if m % f.sign = f.inf ∨ n % f.sign = f.inf then
    (if m % f.sign = 0 ∨ n % f.sign = 0 then f.nan else signs f m n + f.inf)
  else signs f m n + round f (size f (m % f.sign) * size f (n % f.sign)) (2 ^ f.unit)

def div (f : Format) (m n : Nat) : Nat :=
  if f.inf < m % f.sign ∨ f.inf < n % f.sign then f.nan
  else if m % f.sign = f.inf then (if n % f.sign = f.inf then f.nan else signs f m n + f.inf)
  else if n % f.sign = f.inf then signs f m n
  else if n % f.sign = 0 then (if m % f.sign = 0 then f.nan else signs f m n + f.inf)
  else signs f m n + round f (2 ^ f.unit * size f (m % f.sign)) (size f (n % f.sign))

/-- The integer v, rounded. -/
def ofInt (f : Format) (v : Int) : Nat :=
  if 0 ≤ v then round f (2 ^ f.unit * v.toNat) 1 else f.sign + round f (2 ^ f.unit * (-v).toNat) 1

/-- The bits of n, a number in format f, in format t. -/
def convert (f t : Format) (n : Nat) : Nat :=
  if f.inf < n % f.sign then t.nan
  else (if n < f.sign then 0 else t.sign) +
    (if n % f.sign = f.inf then t.inf else round t (2 ^ t.unit * size f (n % f.sign)) (2 ^ f.unit))

/-- The number n without its fraction. n is finite. -/
def truncate (f : Format) (n : Nat) : Int :=
  if n < f.sign then (size f n / 2 ^ f.unit : Nat) else -(size f (n % f.sign) / 2 ^ f.unit : Nat)

/-- Whether an integer type from lo to hi has the number n without its fraction. -/
def Fits (f : Format) (lo hi : Int) (n : Nat) : Prop :=
  n % f.sign < f.inf ∧ lo ≤ truncate f n ∧ truncate f n ≤ hi

instance (f : Format) (lo hi : Int) (n : Nat) : Decidable (Fits f lo hi n) := by
  unfold Fits; infer_instance

/-! Whole numbers near n, a number without a sign. They stay floating-point
numbers: from 1 on, the bits of two neighbors differ by a power of two. -/

/-- The bits of the number 1. -/
def one (f : Format) : Nat := (f.unit + 1 - f.digits) * f.hidden
/-- How far the bits of the whole numbers around n are apart. n is at least 1. -/
def step (f : Format) (n : Nat) : Nat := 2 ^ (f.unit + 1 - n / f.hidden)
/-- The last multiple of d that is not above n. -/
def multiple (d n : Nat) : Nat := n - n % d
def down (f : Format) (n : Nat) : Nat := if n < one f then 0 else multiple (step f n) n
def up (f : Format) (n : Nat) : Nat :=
  if n = 0 then 0 else if n < one f then one f else multiple (step f n) (n + (step f n - 1))
/-- The nearest one. A half goes up. -/
def half (f : Format) (n : Nat) : Nat :=
  if n < one f - f.hidden then 0 else if n < one f then one f else multiple (step f n) (n + step f n / 2)

/-- n keeps its sign. p is for positive numbers and q for the size of others. -/
def whole (f : Format) (p q : Format → Nat → Nat) (n : Nat) : Nat :=
  if n < f.sign then p f n else f.sign + q f (n % f.sign)

def format64 : Format := ⟨9223372036854775808, 9218868437227405312, 9221120237041090561, 52, 4503599627370496, 1074⟩
def format32 : Format := ⟨2147483648, 2139095040, 2143289344, 23, 8388608, 149⟩

end Vergo.Float

namespace Vergo.Float64
def add (a b : BitVec 64) : BitVec 64 := .ofNat 64 (Float.add Float.format64 a.toNat b.toNat)
def sub (a b : BitVec 64) : BitVec 64 := add a (neg b)
def mul (a b : BitVec 64) : BitVec 64 := .ofNat 64 (Float.mul Float.format64 a.toNat b.toNat)
def div (a b : BitVec 64) : BitVec 64 := .ofNat 64 (Float.div Float.format64 a.toNat b.toNat)
def ofInt (v : Int) : BitVec 64 := .ofNat 64 (Float.ofInt Float.format64 v)
def ofFloat32 (a : BitVec 32) : BitVec 64 := .ofNat 64 (Float.convert Float.format32 Float.format64 a.toNat)
def truncate (a : BitVec 64) : Int := Float.truncate Float.format64 a.toNat
abbrev Fits (lo hi : Int) (a : BitVec 64) : Prop := Float.Fits Float.format64 lo hi a.toNat
def floor (a : BitVec 64) : BitVec 64 := .ofNat 64 (Float.whole Float.format64 Float.down Float.up a.toNat)
def ceil (a : BitVec 64) : BitVec 64 := .ofNat 64 (Float.whole Float.format64 Float.up Float.down a.toNat)
def trunc (a : BitVec 64) : BitVec 64 := .ofNat 64 (Float.whole Float.format64 Float.down Float.down a.toNat)
/-- The nearest whole number. A half goes away from 0. -/
def round (a : BitVec 64) : BitVec 64 := .ofNat 64 (Float.whole Float.format64 Float.half Float.half a.toNat)
end Vergo.Float64

namespace Vergo.Float32
def add (a b : BitVec 32) : BitVec 32 := .ofNat 32 (Float.add Float.format32 a.toNat b.toNat)
def sub (a b : BitVec 32) : BitVec 32 := add a (neg b)
def mul (a b : BitVec 32) : BitVec 32 := .ofNat 32 (Float.mul Float.format32 a.toNat b.toNat)
def div (a b : BitVec 32) : BitVec 32 := .ofNat 32 (Float.div Float.format32 a.toNat b.toNat)
def ofInt (v : Int) : BitVec 32 := .ofNat 32 (Float.ofInt Float.format32 v)
def ofFloat64 (a : BitVec 64) : BitVec 32 := .ofNat 32 (Float.convert Float.format64 Float.format32 a.toNat)
def truncate (a : BitVec 32) : Int := Float.truncate Float.format32 a.toNat
abbrev Fits (lo hi : Int) (a : BitVec 32) : Prop := Float.Fits Float.format32 lo hi a.toNat
end Vergo.Float32
