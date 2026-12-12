import Std

namespace Vergo
abbrev Word := Fin 18446744073709551616

def capacity (c u r : Word) : Prop := u.val + r.val ≤ c.val

inductive Outcome where
  | flag (v : Bool)
  | number (n : Nat)
  | divideByZero
  deriving DecidableEq, Repr

def quotient (n d : Word) : Outcome :=
  if d.val = 0 then .divideByZero else .number (n.val / d.val)
end Vergo
