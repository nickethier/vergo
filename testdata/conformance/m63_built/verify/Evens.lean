import Model

-- The result holds the even numbers in their order. One visit per element and
-- one to exit are enough, and nothing panics.
def Contract : Prop :=
  ∀ (xs : List Int) (fuel : Nat), xs.length < fuel → xs.length < 2147483648 →
    implementation xs fuel = .done (xs.filter (fun x => x % 2 = 0))
