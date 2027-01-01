-- On amd64 State has the full domain of Go int, including unnamed values.
def canEdit (s : BitVec 64) : Bool := s == 0

def stateProbe (s : BitVec 64) : Bool × Bool :=
  (canEdit s, !canEdit s || s == 0)

theorem checked (s : BitVec 64) :
    stateProbe s = (decide (s = 0), true) := by
  simp [stateProbe, canEdit]
  apply Bool.eq_iff_iff.mpr
  simp

#print axioms checked
