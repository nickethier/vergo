import Model
open GoRecords

def bump (x : Cell) : Cell := ⟨x.f_N + 1⟩

-- All visits except the last update the first cell. The last visit
-- transfers control directly to the caller after updating the second.
def advanceSpec (leftNil rightNil shared : Bool) : Nat → Nat → Cell → Cell → Step
  | 0, _, _, _ => .exhausted
  | _+1, 0, x, y => .done x y
  | _+1, 1, x, y =>
    if rightNil then .panic x y else .done (if shared then bump y else x) (bump y)
  | f+1, k+2, x, y =>
    if leftNil then .panic x y else
      advanceSpec leftNil rightNil shared f (k+1) (bump x) (if shared then bump x else y)

def Contract : Prop :=
  ∀ a b (x y : Cell) n fuel,
    implementation a b x y n fuel =
      let shared := decide (a ≠ 0 ∧ a = b)
      advanceSpec (decide (a = 0)) (decide (b = 0)) shared fuel n.toNat x (if shared then x else y)
