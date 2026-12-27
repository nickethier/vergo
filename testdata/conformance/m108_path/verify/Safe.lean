import Model

def texts : Nat → List (List (BitVec 8))
  | 0 => [[]]
  | n + 1 => [] :: (texts n).flatMap fun t => [47 :: t, 46 :: t, 97 :: t]

def has (s part : List (BitVec 8)) : Bool := (List.range (s.length + 1)).any fun i => part.isPrefixOf (s.drop i)

-- For every path of up to four of the bytes "/", "." and "a", the result starts
-- with a slash (47), and no element of it is empty, "." or "..".
def Contract : Prop :=
  ∀ p ∈ texts 4, ∃ fuel s, implementation p fuel = .done s ∧ s.head? = some 47 ∧ has s [47, 47] = false ∧
    has (s ++ [47]) [47, 46, 47] = false ∧ has (s ++ [47]) [47, 46, 46, 47] = false
