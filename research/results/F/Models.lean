import Std

-- Handwritten pilot models. Bounds hold only on contract inputs.
def fits (c u r : Nat) : Bool :=
  decide (u ≤ c) && decide (r ≤ c - u)
def fitsRewrite (c u r : Nat) : Bool :=
  if u > c then false else decide (r ≤ c - u)
def fitsWrap (c u r : Nat) : Bool :=
  decide ((u + r) % 18446744073709551616 ≤ c)

def sumLoop : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k+1, i, acc => sumLoop k (i+1) ((acc+i) % 256)

def search (xs : List Nat) (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi =>
    if lo < hi then
      let m := lo + (hi-lo)/2
      match xs[m]? with
      | none => none
      | some v => if v < key then search xs key fuel (m+1) hi
                  else search xs key fuel lo m
    else some lo

def move (a b n : Nat) : Nat × Nat × Bool :=
  if a < n ∨ n > 18446744073709551615 - b then (a,b,false)
  else (a-n,(b+n)%18446744073709551616,true)
def rejectAll (a b _ : Nat) : Nat × Nat × Bool := (a,b,false)
