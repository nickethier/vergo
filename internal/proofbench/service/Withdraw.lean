-- The rule constructs a fresh Account. Its address is non-nil and distinct
-- from all pre-existing cells. Each cell contains only an int64 Balance.
inductive Addr where
  | fresh
  | existing (id : Nat)
  deriving DecidableEq

abbrev Heap := Addr → BitVec 64

def allocate (old : Nat → BitVec 64) (b : BitVec 64) : Heap
  | .fresh => b
  | .existing id => old id

-- Only error nilness is observable here. Both rejection paths preserve
-- the entire heap. A successful write is visible at every equal address.
def withdraw (h : Heap) (self : Addr) (n : BitVec 64) : Heap × Bool :=
  if n.toInt ≤ 0 then (h, false)
  else if n.toInt > (h self).toInt then (h, false)
  else (fun p => if p = self then h self - n else h p, true)

def withdrawProbe (b n : BitVec 64) : BitVec 64 × Bool × Bool :=
  let (after, ok) := withdraw (allocate (fun _ => 0) b) .fresh n
  let result := after .fresh
  (result, ok, decide (b.toInt < 0) || decide (0 ≤ result.toInt))

theorem checked (b n : BitVec 64) (old : Nat → BitVec 64) :
    let (after, ok) := withdraw (allocate old b) .fresh n
    (∀ id, after (.existing id) = old id) ∧
    ok = decide (0 < n.toInt ∧ n.toInt ≤ b.toInt) ∧
    (after .fresh).toInt = (if ok then b.toInt - n.toInt else b.toInt) ∧
    withdrawProbe b n = (after .fresh, ok, true) := by
  by_cases bad : n.toInt ≤ 0
  · simp [withdrawProbe, withdraw, allocate, bad, Int.not_lt.mpr bad]
    omega
  by_cases large : n.toInt > b.toInt
  · simp [withdrawProbe, withdraw, allocate, bad, large, Int.not_le.mpr large]
    omega
  have pos : 0 < n.toInt := by omega
  have fits : n.toInt ≤ b.toInt := by omega
  have safe : ¬ b.ssubOverflow n := by
    have bound := b.toInt_lt
    simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have exactSub := BitVec.toInt_sub_of_not_ssubOverflow safe
  simp [withdrawProbe, withdraw, allocate, bad, large, pos, fits,
        -BitVec.toInt_sub, exactSub]

#print axioms checked
