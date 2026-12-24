import Model

-- Known ends after at most four visits and accepts EUR, USD and GBP.
def Contract : Prop :=
  ∀ code : List (BitVec 8),
    implementation code 4 =
      .done (decide (code = [69, 85, 82] ∨ code = [85, 83, 68] ∨ code = [71, 66, 80]))
