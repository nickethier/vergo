import Model

-- One loop visit for each word, and one to leave the loop.
def Contract : Prop :=
  ∀ (s : GoRecords.Set) (fuel : Nat), s.f_words.length < indexLimit → s.f_words.length < fuel →
    implementation s fuel = .done (s.f_words.foldl (· + ·) 0)
