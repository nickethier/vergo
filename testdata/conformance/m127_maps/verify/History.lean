import Model

-- The third number is in the list only if its key is x.
def names : List (List (BitVec 8)) := [[120], [121], [], [120, 120]]
def numbers : List Int := [-20, -1, 0, 1, 7, 1000]

def Contract : Prop :=
  ∀ k ∈ names, ∀ n ∈ numbers,
    implementation k n 5 = if k = [120] then .done 3 (n + 2) else .done 2 (n + 1)
