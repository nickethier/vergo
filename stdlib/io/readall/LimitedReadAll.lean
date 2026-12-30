import Model
import Target

-- LimitedBytes is io.ReadAll for io.LimitReader(r, n), where r is a bytes.Reader.
-- LimitedString is the same for a strings.Reader. s, i and prevRune are the fields of
-- r, as in ReadAll.lean. The results are the bytes, the fields i and prevRune, the
-- limit that is left, and the error.
--
-- The result has exactly the next n bytes, or all from i on if there are fewer, and
-- the error is nil. The reader moves past these bytes, and the limit goes down by
-- their number. If there is nothing to read, because the limit is not positive or the
-- reader is at or past its end, all fields stay as they were.
--
-- A program can have no reader with a negative position. Go would panic, unless the
-- limit is not positive.
--
-- This holds for all capacities caps that Go can choose for the blocks. The bounds
-- say that the length of s and the capacities fit an int, and n an int64, as in
-- every Go program. Fuel limits the steps that the model may take.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (i prevRune n : Int) (caps : List Int),
    s.length < Target.intLimit → n < 9223372036854775808 → (∀ c ∈ caps, c < Target.intLimit) →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      implementation s i prevRune n caps fuel =
        if n ≤ 0 ∨ s.length ≤ i then .done [] i prevRune n ⟨0⟩
        else if i < 0 then .panic
        else
          let out := (s.drop i.toNat).take n.toNat
          .done out (i + out.length) (-1) (n - out.length) ⟨0⟩
