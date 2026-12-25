import Model

-- All notes follow the earlier ones in their order. Nothing else changes.
def Contract : Prop :=
  ∀ (c : GoRecords.Cart) (notes : List (List (BitVec 8))) (fuel : Nat),
    notes.length < fuel → notes.length < 2147483648 →
    implementation c notes fuel = .done { c with f_Notes := c.f_Notes ++ notes }
