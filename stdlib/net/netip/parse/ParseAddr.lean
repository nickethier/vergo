import Model
import Target

-- This is about parse.go in this directory, which is Go's source after a few edits
-- that source_test.go explains.
--
-- ParseAddr returns for every text, without a panic, if there is enough fuel.
-- Fuel limits the steps that the model may take. The address is valid exactly if
-- there is no error.
--
-- The length of every text in Go fits an int, so the condition leaves out no
-- text that a program can have.
def Contract : Prop :=
  ∀ s : List (BitVec 8), s.length < Target.intLimit →
    ∃ enough, ∀ fuel, enough ≤ fuel →
      ∃ address failed, implementation s fuel = .done address failed ∧ address.f_z.f_made = !failed
