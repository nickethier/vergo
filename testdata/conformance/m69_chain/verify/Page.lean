import Model

-- Page changes the limit only when the size is valid, and then the page always.
def Contract : Prop :=
  ∀ (q : GoRecords.«Query») (page size : Int), 0 ≤ size →
    implementation q page size =
      { q with f_limit := size, f_skip := (BitVec.ofInt 64 (page * size)).toInt }
