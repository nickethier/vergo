import Model

-- The lists of up to n numbers from 1, 11 and 2. The first two end with the same digit.
def lists : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => lists n ++ (lists n).flatMap fun xs => [1 :: xs, 11 :: xs, 2 :: xs]

def ones (xs : List Int) : Int := (xs.countP (· % 10 = 1) : Nat)
def twos (xs : List Int) : Int := (xs.countP (· % 10 = 2) : Nat)

def Contract : Prop :=
  ∀ xs ∈ lists 3, ∃ fuel, implementation xs fuel =
    .done (min (ones xs) 1 + min (twos xs) 1) (max (ones xs) (twos xs))
