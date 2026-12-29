import Model

-- The lists of up to n names from "" and "a".
def lists : Nat → List (List (List (BitVec 8)))
  | 0 => [[]]
  | n + 1 => lists n ++ (lists n).flatMap fun names => [[] :: names, [97] :: names]

-- The answer has the number, the code and at most the first question.
def Contract : Prop :=
  ∀ id code : Int, ∀ names ∈ lists 3, ∃ fuel,
    implementation id code names fuel = .done id code (names.take 1)
