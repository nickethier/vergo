/- Integer quotation carries the source width even when the carrier is
   unbounded. Operands are evaluated by Vergo.value before this dispatch.
   Fault sites are separate, since a Go result can be discarded. -/
namespace Vergo.Integer

inductive Domain where
  | signed (width : Nat)
  | unsigned (width : Nat)
  | bits (width : Nat)

abbrev Domain.T : Domain → Type
  | .signed _ => Int
  | .unsigned _ => Nat
  | .bits w => BitVec w

def Domain.count : (d : Domain) → d.T → Nat
  | .signed _ => Int.toNat
  | .unsigned _ => id
  | .bits _ => BitVec.toNat

-- The mixed natural-number ABI uses modular arithmetic for word casts.
-- The other ABI performs truncation by constructing a destination vector.
inductive Cast where
  | truncate
  | modular

def convert (mode : Cast) : (s d : Domain) → s.T → d.T
  | .signed m, .signed n => fun x => if m ≤ n then x else (BitVec.ofInt n x).toInt
  | .signed _, .unsigned n => fun x => match mode with
    | .modular => (x % (2^n : Int)).toNat
    | .truncate => (BitVec.ofInt n x).toNat
  | .signed _, .bits n => BitVec.ofInt n
  | .unsigned m, .signed n => fun x => match mode with
    | .modular => if m == 8 && decide (m < n) then Int.ofNat x else
        let y := x % 2^n
        if y < 2^(n-1) then Int.ofNat y else Int.ofNat y - Int.ofNat (2^n)
    | .truncate => (BitVec.ofNat n x).toInt
  | .unsigned _, .unsigned n => fun x => match mode with
    | .modular => x % 2^n
    | .truncate => (BitVec.ofNat n x).toNat
  | .unsigned _, .bits n => BitVec.ofNat n
  | .bits _, .signed n => fun x => (BitVec.ofNat n x.toNat).toInt
  | .bits _, .unsigned n => fun x => (BitVec.ofNat n x.toNat).toNat
  | .bits _, .bits n => fun x => BitVec.ofNat n x.toNat

inductive Arithmetic where
  | add
  | addLiteral
  | addBounded
  | divide
  | remainder

def arithmetic (op : Arithmetic) : (d : Domain) → d.T → d.T → d.T
  | .signed w => fun x y => match op with
    | .add => (BitVec.ofInt w (x + y)).toInt
    | .addLiteral => (BitVec.ofInt w (y + x)).toInt
    | .addBounded => x + y
    | .divide => (BitVec.ofInt w (Int.tdiv x y)).toInt
    | .remainder => (BitVec.ofInt w (Int.tmod x y)).toInt
  | .unsigned w => fun x y => match op with
    | .divide => x / y
    | .remainder => x % y
    | _ => (x + y) % (2^w)
  | .bits _ => fun x y => match op with
    | .divide => x / y
    | .remainder => x % y
    | _ => x + y

-- The bounded and literal forms preserve the existing normal forms.
-- The former is legal only when smallBound proves the sum fits.
theorem addBounded_eq {w : Nat} (hw : 0 < w) (x y : Int)
    (lo : -2^(w-1) ≤ x+y) (hi : x+y < 2^(w-1)) :
    arithmetic .addBounded (.signed w) x y = arithmetic .add (.signed w) x y :=
  (BitVec.toInt_ofInt_eq_self hw lo hi).symm

theorem addLiteral_eq (w : Nat) (x y : Int) :
    arithmetic .addLiteral (.signed w) x y = arithmetic .add (.signed w) x y := by
  change (BitVec.ofInt w (y+x)).toInt = (BitVec.ofInt w (x+y)).toInt
  rw [Int.add_comm]

inductive Shift where
  | left
  | right
  | leftSmall
  | rightSmall

def shift (op : Shift) (count : Domain) : (d : Domain) → d.T → count.T → d.T
  | .signed w => fun x y =>
    let n := min (count.count y) w
    match op with
    | .left | .leftSmall => ((BitVec.ofInt w x) <<< n).toInt
    | .right | .rightSmall => x >>> n
  | .unsigned w => fun x y =>
    let n := count.count y
    match op with
    | .left => ((BitVec.ofNat w x) <<< (min n w)).toNat
    | .right => x >>> (min n w)
    | .leftSmall => if n < w then (x <<< n) % (2^w) else 0
    | .rightSmall => x >>> n
  | .bits w => fun x y =>
    let n := count.count y
    match op with
    | .left => x <<< (min n w)
    | .right => x >>> (min n w)
    | .leftSmall => x <<< n
    | .rightSmall => x >>> n

abbrev divisor : (d : Domain) → d.T → Prop
  | .signed _ => fun x => x ≠ 0
  | .unsigned _ => fun x => x ≠ 0
  | .bits _ => fun x => x ≠ 0

abbrev shiftCount (_width : Nat) (n : Int) := 0 ≤ n

end Vergo.Integer
