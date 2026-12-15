import Model

def Contract : Prop :=
  ∀ (order : GoRecords.bigEndian) (bs : List (BitVec 8)),
    implementation order bs =
      match bs with
      | a :: b :: _ => .done (a ++ b)
      | _ => .panic
