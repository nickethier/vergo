import Model

def Contract : Prop :=
  ∀ (a b c : Nat) (desc : Bool),
    let out := implementation a b c desc
    (if desc then out.1 ≥ out.2.1 ∧ out.2.1 ≥ out.2.2
     else out.1 ≤ out.2.1 ∧ out.2.1 ≤ out.2.2) ∧
    (out = (a,b,c) ∨ out = (a,c,b) ∨ out = (b,a,c) ∨
     out = (b,c,a) ∨ out = (c,a,b) ∨ out = (c,b,a))
