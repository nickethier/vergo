import Model

def readCount (x : GoRecords.BoolCounts) (k : Bool) : BitVec 64 :=
  if k then (if x.f_HasTrue then x.f_TrueCount else 0)
  else (if x.f_HasFalse then x.f_FalseCount else 0)

def increment (x : GoRecords.BoolCounts) (k : Bool) : GoRecords.BoolCounts :=
  if k then { x with f_HasTrue := true, f_TrueCount := readCount x k + 1 }
  else { x with f_HasFalse := true, f_FalseCount := readCount x k + 1 }

def stepCorrect : Prop :=
  ∀ a b (x y : GoRecords.BoolCounts) k, implementation a b x y k =
    if a = 0 then .panic else
      .done (increment x k, if a = b then increment x k else y)

def runCounts (x : GoRecords.BoolCounts) : List Bool → Option GoRecords.BoolCounts
  | [] => some x
  | k :: ks =>
    match implementation 1 0 x x k with
    | .done (z, _) => runCounts z ks
    | _ => none

def Contract : Prop := stepCorrect ∧
  ∀ ks x, ∃ z, runCounts x ks = some z ∧
    ∀ k, readCount z k = readCount x k + BitVec.ofNat 64 (ks.count k)
