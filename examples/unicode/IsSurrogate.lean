import Model
import UnicodeScalar

-- The specification holds over all Int, including the entire Go rune domain.
def Contract : Prop :=
  ∀ r : Int, implementation r = decide (UnicodeScalar.surrogate r)
