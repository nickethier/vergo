import Model

-- Capacity ends after four visits. It adds up the tiers that are large enough.
def Contract : Prop :=
  ∀ least : Int,
    implementation least 4 = .done
      ((if least ≤ 1 then 1 else 0) + (if least ≤ 20 then 20 else 0) + (if least ≤ 300 then 300 else 0))
