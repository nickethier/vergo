import Model
import Target

-- Quote returns for every text, without a panic, if there is enough fuel. Fuel
-- limits the steps that the model may take. The result starts and ends with a
-- double quote, which is the character 34.
--
-- Go reserves memory for 3*len(s)/2 bytes. For a text so long that 3*len(s) does
-- not fit an int, Go panics instead.
def Contract : Prop :=
  ∀ s : List (BitVec 8), 3 * s.length < Target.intLimit →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      ∃ text, implementation s fuel = .done (34 :: text ++ [34])
