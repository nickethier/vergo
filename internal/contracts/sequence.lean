import Model

def request (p : Pool) (n : Nat) : Pool × Bool :=
  if n ≤ p.a ∧ p.b + n < 2^64 then (⟨p.a - n, p.b + n⟩, true) else (p, false)

-- Both requests run, including when the first was rejected.
def TwoRequests : Prop :=
  ∀ (p : Pool) (n m : Nat),
    p.a < 2^64 → p.b < 2^64 → n < 2^64 → m < 2^64 →
    let first := request p n
    let second := request first.1 m
    let result := implementation p n m
    result = (second.1, first.2, second.2) ∧
    result.1.a + result.1.b = p.a + p.b

-- The unbounded sequence driver is a Lean fold over the extracted Go step.
def FoldConservation : Prop :=
  ∀ (p : Pool) (ns : List Nat),
    p.a < 2^64 → p.b < 2^64 → (∀ n ∈ ns, n < 2^64) →
    let q := ns.foldl (fun state n => (Transfer.implementation state n).1) p
    q.a + q.b = p.a + p.b

def Contract : Prop := TwoRequests ∧ FoldConservation
