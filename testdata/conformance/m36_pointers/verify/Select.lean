import Model

def expected {w : Nat} (a b c : BitVec w) (x y z : GoRecords.Cell) (first second : Bool) :=
  let chosen := if first then a else if second then b else c
  let read := fun id fallback =>
    if id = 0 then fallback else if id = a then x else if id = b then y else z
  let result := (read chosen ⟨7⟩).f_N + 1
  let post := fun id fallback =>
    if id ≠ 0 ∧ id = chosen then GoRecords.Cell.mk result else read id fallback
  (result, post a x, post b y, post c z)

def Contract : Prop :=
  ∀ a b c (x y z : GoRecords.Cell) first second,
    implementation a b c x y z first second = expected a b c x y z first second
