import Model

-- The loop needs one visit per byte at most and one to exit.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), s.length < fuel →
    implementation s fuel = .done (s.dropWhile (fun b => b = 32))
