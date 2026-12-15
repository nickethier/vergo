import Model

def Contract : Prop :=
  ∀ (c : GoRecords.Counter) (up : Bool),
    let n := if up then c.f_N + 1 else c.f_N - 1
    implementation c up = (c.f_N, n, { c with f_N := n })
