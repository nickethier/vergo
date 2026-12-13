theorem freelistDecision (m : GoRecords.Meta) (b : GoRecords.InBucket) (f : BitVec 64) :
    let updated := SetFree.implementation m f
    let replaced := Replace.implementation updated b
    Free.implementation updated = f ∧
    Persisted.implementation updated = decide (f ≠ 0xffffffffffffffff) ∧
    Free.implementation replaced = f ∧
    Persisted.implementation replaced = decide (f ≠ 0xffffffffffffffff) := by
  dsimp only
  rw [SetFree.proved m f, Replace.proved]
  exact ⟨Free.proved _, Persisted.proved _, Free.proved _, Persisted.proved _⟩

theorem rootReplacement (m : GoRecords.Meta) (r s f : BitVec 64) :
    let b := Bucket.implementation r s
    Replace.implementation m b = { m with f_root := ⟨r, s⟩ } ∧
    Replace.implementation (SetFree.implementation m f) b =
      SetFree.implementation (Replace.implementation m b) f := by
  dsimp only
  have header : Bucket.implementation r s = ⟨r, s⟩ := by
    have h := Bucket.proved r s
    cases e : Bucket.implementation r s
    rw [e] at h
    simp only at h
    rw [h.1, h.2]
  rw [header, Replace.proved, SetFree.proved, Replace.proved, SetFree.proved]
  exact ⟨rfl, rfl⟩

theorem transactionRoundTrip (m : GoRecords.Meta) :
    Tx.implementation (Inc.implementation m) = m.f_txid + 1 ∧
    Tx.implementation (Dec.implementation m) = m.f_txid - 1 ∧
    Dec.implementation (Inc.implementation m) = m ∧
    Inc.implementation (Dec.implementation m) = m := by
  rw [Inc.proved m, Dec.proved m, Dec.proved, Inc.proved]
  refine ⟨Tx.proved _, Tx.proved _, ?_, ?_⟩
  · simp [BitVec.add_sub_cancel]
  · simp [BitVec.sub_add_cancel]
