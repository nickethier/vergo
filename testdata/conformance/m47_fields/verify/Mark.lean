import Model

-- The counter wraps. Every other field and counter keeps its value.
def Contract : Prop :=
  ∀ (l : GoRecords.Lexer) (kind : Int),
    implementation l kind =
      if h : 0 ≤ kind ∧ kind.toNat < 4 then
        let next := l.f_seen[kind.toNat] + 1
        .done (next, { l with f_seen := l.f_seen.set kind.toNat next })
      else .panic
