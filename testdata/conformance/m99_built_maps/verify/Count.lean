import Model

-- The map has exactly the strings of xs, each with the number of times that it
-- occurs. Where a list has a key twice, a lookup takes the first entry.
def Contract : Prop :=
  ∀ (xs : List (List (BitVec 8))) (fuel : Nat), xs.length < fuel → xs.length < 2147483648 →
    ∃ m, implementation xs fuel = .done m ∧
      ∀ x, m.lookup x = if x ∈ xs then some (xs.count x : Int) else none
