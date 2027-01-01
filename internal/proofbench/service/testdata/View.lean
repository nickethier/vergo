-- One immutable backing object per call. A missing backing models nil.
-- Validate before projecting, since List.take and List.drop truncate silently.
def visible {α : Type} (backing : Option (List α)) (off len cap : Nat) :
    Option (List α) :=
  let data := backing.getD []
  if len ≤ cap ∧ off + cap ≤ data.length then
    some ((data.drop off).take len)
  else none
