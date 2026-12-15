import Model

def Contract : Prop :=
  ∀ (grow : Storage.Grow) (x y : Window),
    x.data.length + y.data.length < storageLimit →
    let merged := x.data.merge y.data (fun a b => decide (a < b))
    implementation grow x y = some ⟨merged, [], 0, 0⟩ ∧
    merged.Perm (x.data ++ y.data) ∧
    (x.data.Pairwise (· ≤ ·) → y.data.Pairwise (· ≤ ·) → merged.Pairwise (· ≤ ·))
