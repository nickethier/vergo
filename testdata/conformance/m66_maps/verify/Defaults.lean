import Model

-- The new entry replaces a default with the same key and leaves the others.
def Contract : Prop :=
  (∀ value : List (BitVec 8), implementation [80, 79, 82, 84] value = ⟨true, value⟩) ∧
  (∀ value : List (BitVec 8),
    implementation [68, 69, 86] value = ⟨decide (value = [49]), [56, 48]⟩) ∧
  ∀ key value : List (BitVec 8),
    key ≠ [68, 69, 86] → key ≠ [80, 79, 82, 84] → implementation key value = ⟨true, [56, 48]⟩
