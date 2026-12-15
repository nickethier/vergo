import Model

def Contract : Prop :=
  ∀ (l : GoRecords.Ledger) (enabled bonus : Bool),
    let balance := if enabled then l.f_Balance + (if bonus then 2 else 1) else l.f_Balance
    implementation l enabled bonus = (balance, { l with f_Balance := balance })
