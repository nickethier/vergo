import Model

def Contract : Prop :=
  ∀ (order : GoRecords.littleEndian) (bs : List (BitVec 8)),
    implementation order bs =
      match bs with
      | a :: b :: c :: d :: e :: f :: g :: h :: _ => .done (h ++ (g ++ (f ++ (e ++ (d ++ (c ++ (b ++ a)))))))
      | _ => .panic
