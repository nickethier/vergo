import Model

-- Balanced residues implement signed addition at the selected Go int width.
def Contract : Prop :=
  ∀ s other : GoRecords.Stats,
    implementation s other =
      { f_Keys := (s.f_Keys + other.f_Keys).bmod (2 * indexLimit.toNat)
        f_Depth := max s.f_Depth other.f_Depth
        f_Bytes := (s.f_Bytes + other.f_Bytes).bmod (2 * indexLimit.toNat) }
