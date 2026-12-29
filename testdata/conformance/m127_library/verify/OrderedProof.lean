import Contract

theorem proved : Contract := by
  intro xs
  simpa [implementation] using Vergo.Sort.unstable_perm _ _ xs
