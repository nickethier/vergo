import Model

def matchesByte (t x : BitVec 8) := decide (x = t)
def searchRun (xs : List (BitVec 8)) (t : BitVec 8) := run xs t

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) (t : BitVec 8), (xs.length : Int) < indexLimit →
    implementation xs t (xs.length + 1) =
      if xs.findIdx (matchesByte t) = xs.length then .done (-1)
      else .done (xs.findIdx (matchesByte t))
