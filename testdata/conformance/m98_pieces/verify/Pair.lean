import Model

-- Both texts are in quotation marks (34), with a comma (44) between them.
def Contract : Prop :=
  ∀ x y : List (BitVec 8), implementation x y = [34] ++ x ++ [34, 44, 34] ++ y ++ [34]
