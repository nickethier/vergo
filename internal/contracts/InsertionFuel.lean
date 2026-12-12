import Std

/- A visit executes one loop header and the straight-line blocks through the
next header. The final failed outer test also costs one visit. This models
the proposed control states for insertionSortOrdered on a valid range.
Connecting these transitions to the Go SSA is a separate obligation. -/
namespace InsertionFuel

inductive State where
  | outer (i : Nat)
  | inner (i j : Nat)
  | done

-- The two possible exits from the inner loop have the same successor.
inductive Edge (lo hi : Nat) : State → State → Prop where
  | enter {i} (left : lo < i) (active : i < hi) : Edge lo hi (.outer i) (.inner i i)
  | shift {i j} (left : lo < j) : Edge lo hi (.inner i j) (.inner i (j-1))
  | advance {i j} : Edge lo hi (.inner i j) (.outer (i+1))
  | finish {i} (stop : hi ≤ i) : Edge lo hi (.outer i) .done

def remaining (lo hi : Nat) : State → Nat
  | .outer i => (hi-i) * (hi-lo+1) + 1
  | .inner i j => (hi-(i+1)) * (hi-lo+1) + (j-lo) + 2
  | .done => 0

theorem decreases {lo hi : Nat} {s t : State} (edge : Edge lo hi s t) :
    remaining lo hi t < remaining lo hi s := by
  cases edge with
  | @enter i left active =>
    simp only [remaining]
    rw [show hi - i = (hi - (i+1)) + 1 by omega, Nat.succ_mul]
    omega
  | shift left => simp only [remaining]; omega
  | advance => simp only [remaining]; omega
  | finish stop => simp only [remaining]; omega

theorem initial_bound (lo hi : Nat) :
    remaining lo hi (.outer (lo+1)) ≤ (hi-lo+1)^2 := by
  simp only [remaining, Nat.pow_two]
  have fits := Nat.mul_le_mul_right (hi-lo+1) (show hi-(lo+1) ≤ hi-lo by omega)
  rw [Nat.succ_mul (hi-lo)]
  omega

end InsertionFuel
