import Model

-- The lists of up to four numbers from 0 to 2.
def lists : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => lists n ++ (lists n).flatMap fun xs => [0 :: xs, 1 :: xs, 2 :: xs]

def repeated : List Int → Bool
  | [] => false
  | x :: xs => xs.contains x || repeated xs

def Contract : Prop :=
  ∀ xs ∈ lists 3, ∃ fuel, implementation xs fuel = .done (repeated xs)
