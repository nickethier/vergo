import Model

-- The texts of up to four characters, each a letter or a dot.
def texts : Nat → List (List (BitVec 8))
  | 0 => [[]]
  | n + 1 => texts n ++ (texts n).flatMap fun s => [97 :: s, 46 :: s]

-- A text has an empty part if a dot comes first, last or after another dot, or if
-- the text itself is empty.
def empty : BitVec 8 → List (BitVec 8) → Bool
  | before, [] => before == 46
  | before, b :: s => before == 46 && b == 46 || empty b s

def Contract : Prop :=
  ∀ s ∈ texts 4, ∃ fuel, implementation s fuel = .done (empty 46 s)
