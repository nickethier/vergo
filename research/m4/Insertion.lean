import InsertionStep
import InsertionFuel

/- Executable design experiment. This transition function is handwritten.
It has no generated Agreement certificate and does not verify Go source. -/
namespace M4.Insertion
open M4.InsertionStep InsertionFuel

def run (lo hi : Nat) : Nat → State → List Nat → Option (List Nat)
  | 0, _, _ => none
  | f+1, .outer i, xs =>
    if i < hi then run lo hi f (.inner i i) xs else some xs
  | f+1, .inner i j, xs =>
    if lo < j ∧ read xs j < read xs (j-1) then
      run lo hi f (.inner i (j-1)) (swapLeft xs j)
    else run lo hi f (.outer (i+1)) xs
  | _+1, .done, xs => some xs

def invariant (lo hi : Nat) (xs : List Nat) : State → Prop
  | .outer i => lo < i ∧ SortedSegment xs lo i
  | .inner i j => lo ≤ j ∧ j ≤ i ∧ i < hi ∧ KeyInvariant xs lo (i+1) j
  | .done => False

def Correct (lo hi : Nat) (xs : List Nat) (result : Option (List Nat)) : Prop :=
  ∃ ys, result = some ys ∧ SortedSegment ys lo hi ∧ ys.Perm xs ∧
    ∀ k, k < lo ∨ hi ≤ k → ys[k]? = xs[k]?

theorem run_correct (lo hi fuel : Nat) (state : State) (xs : List Nat)
    (valid : hi ≤ xs.length) (inv : invariant lo hi xs state)
    (enough : remaining lo hi state ≤ fuel) :
    Correct lo hi xs (run lo hi fuel state xs) := by
  induction fuel generalizing state xs with
  | zero =>
    cases state <;> simp [invariant, remaining] at inv enough
  | succ fuel ih =>
    cases state with
    | done => exact False.elim inv
    | outer i =>
      obtain ⟨left, sorted⟩ := inv
      rw [run]
      split
      · rename_i active
        have dec := decreases (Edge.enter left active)
        exact ih _ xs valid ⟨by omega, Nat.le_refl i, active, keyInvariant_of_sortedPrefix sorted⟩ (by omega)
      · rename_i stop
        refine ⟨xs, rfl, ?_, List.Perm.refl _, fun _ _ => rfl⟩
        intro a b ha hab hb
        exact sorted ha hab (by omega)
    | inner i j =>
      obtain ⟨loJ, ji, active, key⟩ := inv
      rw [run]
      split
      · rename_i move
        have dec := decreases (Edge.shift (i := i) (hi := hi) move.1)
        have next := swapLeft_invariant move.1 (by omega) (by omega) key move.2
        obtain ⟨ys, output, sorted, perm, frame⟩ :=
          ih (.inner i (j-1)) (swapLeft xs j) (by simpa using valid)
            ⟨by omega, by omega, active, next⟩ (by omega)
        refine ⟨ys, output, sorted, perm.trans (swapLeft_perm (by omega)), ?_⟩
        intro k outside
        exact (frame k outside).trans (swapLeft_getElem?_exterior move.1 (by omega) outside)
      · rename_i stop
        have dec := decreases (Edge.advance (lo := lo) (hi := hi) (i := i) (j := j))
        exact ih (.outer (i+1)) xs valid
          ⟨by omega, sortedSegment_of_stop key (by omega)⟩ (by omega)

theorem sort_correct (xs : List Nat) (lo hi : Nat) (_ordered : lo ≤ hi) (valid : hi ≤ xs.length) :
    Correct lo hi xs (run lo hi ((hi-lo+1)^2) (.outer (lo+1)) xs) := by
  apply run_correct _ _ _ _ _ valid
  · refine ⟨by omega, ?_⟩
    intro a b ha hab hb
    omega
  · exact initial_bound lo hi

example : run 1 5 25 (.outer 2) [9,4,2,2,1,0] = some [9,1,2,2,4,0] := by decide

end M4.Insertion
