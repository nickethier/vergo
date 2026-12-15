import Model

def Contract : Prop :=
  ∀ (order : GoRecords.bigEndian) (bs : List (BitVec 8)),
    implementation order bs =
      match bs with
      | a :: b :: c :: d :: e :: f :: g :: h :: _ => .done (a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))))
      | _ => .panic
