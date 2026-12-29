import Model

-- The texts of up to n characters from "a" and ".".
def texts : Nat → List (List (BitVec 8))
  | 0 => [[]]
  | n + 1 => texts n ++ (texts n).flatMap fun s => [97 :: s, 46 :: s]

-- A star replaces everything before the first dot.
def Contract : Prop :=
  ∀ s ∈ texts 3, ∃ fuel, implementation s fuel = .done (42 :: s.dropWhile (· != 46))
