import Model
import Trace

open GoRecords Machine

def wordModulus : Nat := 2 * T_Add.indexLimit.toNat

def Signed (p : Point) : Prop :=
  let limit := T_Add.indexLimit
  (-limit ≤ p.f_X ∧ p.f_X < limit) ∧ (-limit ≤ p.f_Y ∧ p.f_Y < limit)

-- Run the same events on unbounded integers and reduce only the final coordinates.
def exactStep (p : Int × Int) : Event → Int × Int
  | .on_Add q => (p.1 + q.f_X, p.2 + q.f_Y)
  | .on_Sub q => (p.1 - q.f_X, p.2 - q.f_Y)
  | .on_Mul k => (p.1 * k, p.2 * k)

def signedPoint (p : Int × Int) : Point :=
  ⟨p.1.bmod wordModulus, p.2.bmod wordModulus⟩

def Contract : Prop :=
  ∀ (start : Point) (events : List Event), Signed start →
    let result := Vergo.Trace.run step start events
    result = signedPoint (Vergo.Trace.run exactStep (start.f_X, start.f_Y) events) ∧
    Signed result
