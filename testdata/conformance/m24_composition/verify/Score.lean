import Model

def counted (x : BitVec 64) (b : BitVec 8) := if b = 0 then x else x + 1

def Contract : Prop :=
  ∀ (xs : List (BitVec 8)) (x : BitVec 64) (extra : Nat),
    implementation xs x (3 + extra) =
      match xs with
      | a :: b :: _ => .done (counted (counted x a) b)
      | _ => .panic
