
structure Window where
  data : List Nat
  spare : List Nat
  origin : Nat
  offset : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Storage
abbrev Grow := Nat → Nat → Nat
abbrev Edge := Option (Sum Window (List Window))
def borrow (x : Window) (i : Nat) : Window := { x with origin := i, offset := 0 }
def len (x : Window) := x.data.length
def cap (x : Window) := x.data.length + x.spare.length
def head (x : Window) := x.data.headD 0
def alloc (n m : Nat) : Window := ⟨List.replicate n 0, List.replicate (m-n) 0, 0, 0⟩
def window (x : Window) (l h m : Nat) : Window :=
  let all := x.data ++ x.spare
  ⟨(all.take h).drop l, (all.take m).drop h, x.origin, x.offset+l⟩
def copyAt (x dst src : Window) : Window :=
  let all := x.data ++ x.spare
  let written := src.data.take dst.data.length
  let new := all.take dst.offset ++ written ++ all.drop (dst.offset + written.length)
  ⟨new.take x.data.length, new.drop x.data.length, x.origin, x.offset⟩
def copied (dst src : Window) := min (len dst) (len src)
def refresh (root old : Window) :=
  window root old.offset (old.offset + len old) (old.offset + cap old)
def observe (root dst extended : Window) :=
  if len extended ≤ cap dst then
    copyAt root { dst with data := dst.data ++ dst.spare } extended
  else root
def extend (grow : Grow) (x y : Window) : Window :=
  let n := x.data.length + y.data.length
  let tail := if y.data.length ≤ x.spare.length then x.spare.drop y.data.length
              else List.replicate (grow (cap x) n) 0
  ⟨x.data ++ y.data, tail, 0, if y.data.length ≤ x.spare.length then x.offset else 0⟩
def clearSpare (x dst : Window) : Window :=
  { x with spare := List.replicate (len dst) 0 ++ x.spare.drop (len dst) }
-- Storage keeps machine ints as unsigned bit patterns. For valid windows,
-- negative indices exceed every capacity, so bounds use Nat ordering.
def add (limit a b : Nat) := Vergo.wrap (a+b) (2*limit)
@[simp] theorem add_of_lt {limit a b : Nat} (h : a+b < limit) : add limit a b = a+b :=
  Nat.mod_eq_of_lt (by omega)
def signedLt (limit a b : Nat) :=
  decide (Vergo.signedWord a (2*limit) limit < Vergo.signedWord b (2*limit) limit)
def signedGt (limit a b : Nat) := signedLt limit b a
def lt (a b : Nat) := decide (a < b)
def gt (a b : Nat) := decide (a > b)
def eq (a b : Nat) := decide (a = b)
def ne (a b : Nat) := decide (a ≠ b)

def run (step : List Window → Edge) : Nat → Edge → Option Window
  | _, none => none
  | _, some (.inl result) => some result
  | 0, some (.inr _) => none
  | n+1, some (.inr slots) => run step n (step slots)
end Storage
