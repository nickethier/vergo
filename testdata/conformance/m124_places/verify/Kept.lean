import Model

-- The lists of up to n numbers from -1, 0, 1 and 2.
def lists : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => lists n ++ (lists n).flatMap fun xs => [-1 :: xs, 0 :: xs, 1 :: xs, 2 :: xs]

def Contract : Prop :=
  ∀ xs ∈ lists 3, ∃ fuel, implementation xs fuel = .done (xs.filter (0 < ·))
