import Model

def Contract : Prop :=
  ∀ xs n fuel, implementation xs n fuel =
    if fuel = 0 then .exhausted else
    match xs with
    | [] => if n = 0 then .done [] else .panic []
    | a :: tail => if fuel ≤ n.toNat then .exhausted
      else .done ((a + BitVec.ofNat 64 n.toNat) :: tail)
