import Model

def Contract : Prop :=
  ∀ (m : GoRecords.Meter) (enabled : Bool),
    let p := m.f_Counters.f_Pair
    let next : GoRecords.Pair := ⟨p.f_Count + 1, p.f_Count⟩
    implementation m enabled =
      (p.f_Backup, if enabled then { m with f_Counters := { m.f_Counters with f_Pair := next } } else m)
