-- The abstract state is the mathematical remaining quota.
abbrev TraceState := Nat

def traceInitial : List String → List TraceState
  | [n] => n.toNat?.toList
  | _ => []

def traceNext (remaining : TraceState) (method : String)
    (args obs : List String) : List TraceState :=
  match method, args with
  | "Quota.Reset", [] => if obs == ["returned", "0"] then [0] else []
  | "Quota.Take", [raw] =>
    match raw.toNat? with
    | none => []
    | some n =>
      let ok := decide (n ≤ remaining)
      let after := if ok then remaining - n else remaining
      if obs == ["returned", toString after, toString ok] then [after] else []
  | _, _ => []
