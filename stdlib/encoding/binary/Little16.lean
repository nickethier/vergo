import Model

def Contract : Prop :=
  ∀ (order : GoRecords.littleEndian) (bs : List (BitVec 8)),
    implementation order bs =
      match bs with
      | a :: b :: _ => .done (b ++ a)
      | _ => .panic
