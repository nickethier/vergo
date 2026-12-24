import Model

-- The result is the final receiver, which is also what the Go method returns.
def Contract : Prop :=
  ∀ (q : GoRecords.«Query») (n : Int),
    implementation q n =
      if n < 0 then { q with f_bad := true } else { q with f_limit := n }
