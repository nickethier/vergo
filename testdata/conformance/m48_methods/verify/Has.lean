import Model

-- A bit outside the set is absent. A bit inside it whose word is missing
-- panics, because nothing in Set relates size to words.
def Contract : Prop :=
  ∀ (s : GoRecords.Set) (i : Int), s.f_size < indexLimit →
    implementation s i =
      if 0 ≤ i ∧ i < s.f_size then
        if h : i.toNat / 64 < s.f_words.length then
          .done (s.f_words[i.toNat / 64].getLsbD (i.toNat % 64))
        else .panic
      else .done false
