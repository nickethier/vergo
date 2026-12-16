import Model

def matchesByte (_ x : BitVec 8) := decide (x ≠ 0)
def searchRun (xs : List (BitVec 8)) (_ : BitVec 8) := run xs

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) (t : BitVec 8), (xs.length : Int) < indexLimit →
    implementation xs (xs.length + 1) =
      if xs.findIdx (matchesByte t) = xs.length then .done (-1)
      else .done (xs.findIdx (matchesByte t))
