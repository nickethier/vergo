import Model
import Target

-- What slices.CompactFunc promises, for any comparison eq: the first element
-- stays, and each other one stays unless it is equal to the one before it in the
-- list that the function got. eq gets the element first, then the one before it.
def rest (eq : BitVec 32 → BitVec 32 → Bool) : BitVec 32 → List (BitVec 32) → List (BitVec 32)
  | _, [] => []
  | before, x :: xs => if eq x before then rest eq x xs else x :: rest eq x xs

def compact (eq : BitVec 32 → BitVec 32 → Bool) : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | x :: xs => x :: rest eq x xs

-- The comparison is a table with a row of the given width for each number, which
-- a and b choose freely. Nothing says that it is symmetric or transitive, or that
-- an element is equal to itself. Outside the table the answer is false.
def related (rel : List Bool) (width a b : BitVec 32) : Bool :=
  (rel[a.toNat * width.toNat + b.toNat]?).getD false

-- Go's code and the shorter code that Vergo uses instead both follow this
-- contract, so they return the same. The two bounds say that the lengths fit an
-- int, as in every Go program. Fuel limits the steps that the model may take, so
-- this also says that the code returns, and without a panic.
def Contract : Prop :=
  ∀ (list : List (BitVec 32)) (rel : List Bool) (width : BitVec 32),
    list.length < Target.intLimit → rel.length < Target.intLimit →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      implementation list rel width fuel = .done (compact (related rel width) list)
