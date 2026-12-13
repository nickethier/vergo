-- The replay assembles these namespaces from the actual generated models
-- and the reviewed contracts and proofs in the bbolt checkout.
theorem bucketRoundTrip (h : GoRecords.InBucket) (s : BitVec 64) :
    let updated := Advance.implementation (SetSequence.implementation h s)
    Sequence.implementation updated = s + 1 ∧ Root.implementation updated = h.f_root := by
  dsimp only
  rw [SetSequence.proved h s, Advance.proved]
  exact ⟨Sequence.proved _ _, Root.proved _ _⟩

theorem pageRoundTrip (h : GoRecords.Page) (f n : BitVec 16) :
    let updated := SetFlags.implementation h f
    Valid.implementation updated = decide (f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 16) ∧
    Valid.implementation (SetCount.implementation updated n) = Valid.implementation updated := by
  dsimp only
  rw [SetFlags.proved h f, SetCount.proved]
  constructor
  · exact Valid.proved _ _ _ _
  · exact (Valid.proved h.f_id f n h.f_overflow).trans
      (Valid.proved h.f_id f h.f_count h.f_overflow).symm

theorem leafRoundTrip (h : GoRecords.leafPageElement) (f : BitVec 32) :
    IsBucket.implementation (SetLeaf.implementation h f) = f.getLsbD 0 := by
  rw [SetLeaf.proved h f]
  exact IsBucket.proved _ _ _ _

example (p : GoRecords.Page) (l : GoRecords.leafPageElement) :
    Valid.implementation (SetFlags.implementation p 3) = false ∧
    IsBucket.implementation (SetLeaf.implementation l 3) = true := by
  exact ⟨(pageRoundTrip p 3 0).1, leafRoundTrip l 3⟩
