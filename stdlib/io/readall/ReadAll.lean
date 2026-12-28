import Model
import Target

-- Bytes is io.ReadAll for a bytes.Reader, and String is the same for a
-- strings.Reader. s, i and prevRune are the fields of the reader: its bytes, its
-- position, and the start of the rune that was read last.
--
-- The result has exactly the bytes from i on, and the error is nil. A position at
-- or past the end leaves no bytes. The reader is then at its end, where prevRune
-- is -1. If nothing was left, both fields stay as they were.
--
-- A program can have no reader with a negative position. Go would panic.
--
-- This holds for all capacities caps that Go can choose for the blocks. The two
-- bounds say that the length of s and the capacities fit an int, as in every Go
-- program. Fuel limits the steps that the model may take.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (i prevRune : Int) (caps : List Int),
    s.length < Target.intLimit → (∀ c ∈ caps, c < Target.intLimit) →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      implementation s i prevRune caps fuel =
        if i < 0 then .panic
        else if i < s.length then .done (s.drop i.toNat) s.length (-1) ⟨0⟩
        else .done [] i prevRune ⟨0⟩
