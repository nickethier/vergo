import Model

def Contract : Prop :=
  ∀ v w : GoRecords.Version,
    implementation v w = true ↔
      w.f_Major < v.f_Major ∨ v.f_Major = w.f_Major ∧ w.f_Minor < v.f_Minor
