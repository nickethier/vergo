import Model

def Contract : Prop :=
  ∀ (order : GoRecords.littleEndian) (bs : List (BitVec 8)),
    implementation order bs =
      match bs with
      | a :: b :: c :: d :: _ => .done (d ++ (c ++ (b ++ a)))
      | _ => .panic
