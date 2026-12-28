import Model
import Target
import PaddedText

-- This is about number.go in this directory, which is Go's source after a few
-- edits that number_test.go explains.
--
-- Whole writes the number behind the text old, exactly as Vergo trusts fmt.Sprintf
-- to write it for %d, %4d, %04d and %-4d. PaddedText holds those definitions.
-- Without a width, the least number of characters is 0.
--
-- fmt accepts no width above 1000000. The text old can have any length that leaves
-- room for the number. Fuel limits the steps that the model may take, so this also
-- says that the code returns, and without a panic.
def Contract : Prop :=
  ∀ (old : List (BitVec 8)) (u : BitVec 64) (isSigned zero minus widPresent : Bool) (wid : Int),
    0 ≤ wid → wid ≤ 1000000 → old.length + 1000100 < Target.intLimit →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      let n : Int := if isSigned then u.toInt else u.toNat
      let width := if widPresent then wid.toNat else 0
      implementation old u isSigned zero minus widPresent wid fuel =
        .done (old ++
          if minus then PaddedText.spaceFilled width n
          else if zero then PaddedText.zeroPadded width n
          else PaddedText.spacePadded width n)
