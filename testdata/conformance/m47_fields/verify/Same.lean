import Model

-- Go does not compare blank fields. Their value is always zero.
def Contract : Prop :=
  ∀ (a b : GoRecords.Label), a.blank1 = b.blank1 →
    implementation a b = decide (a.f_name = b.f_name ∧ a.f_tag = b.f_tag)
