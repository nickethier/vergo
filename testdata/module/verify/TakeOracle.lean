-- A standalone executable reference for Quota.Take.
def request? (inputs : List String) : Option (Nat × Nat) := do
  let [q, n] := inputs | none
  return (← q.toNat?, ← n.toNat?)

def admit (inputs : List String) : Bool :=
  (request? inputs).isSome

def takeSpec (q n : Nat) : Nat × Bool :=
  if n ≤ q then (q - n, true) else (q, false)

def accepts (inputs : List String) (status : String)
    (results state : List String) : Bool :=
  match request? inputs with
  | none => false
  | some (q, n) =>
    let (remaining, taken) := takeSpec q n
    status == "returned" && results == [toString remaining, toString taken] && state.isEmpty
