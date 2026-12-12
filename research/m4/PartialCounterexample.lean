
/- Append to the partial-insertion model emitted without a proof.
   Only the predecessor hypothesis has been removed. -/
namespace Counterexample

def tail : List Nat := List.range' 4 47 ++ [99]
def input : List Nat := [9, 2, 3, 1] ++ tail
def output : List Nat := [1, 9, 2, 3] ++ tail

theorem without_predecessor :
    input.length < Target.intLimit ∧ 1 < (51 : Nat) ∧ 51 ≤ input.length ∧
    ¬ M4.PartialStep.Bounded input 1 51 ∧
    interpreted input 1 51 = some (true, output) ∧
    output.take 1 ≠ input.take 1 ∧
    ¬ ((output.drop 1).take 50).Pairwise (· ≤ ·) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro bound
    exact (by decide : ¬ M4.InsertionStep.read input (1 - 1) ≤ M4.InsertionStep.read input 3)
      (bound (by decide) 3 (by decide) (by decide))
  · rw [← validated.2.2.2]
    decide

end Counterexample

#print axioms Counterexample.without_predecessor
