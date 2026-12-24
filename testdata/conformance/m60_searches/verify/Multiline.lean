import Model

def Contract : Prop := ∀ s : List (BitVec 8), implementation s = true ↔ 10 ∈ s
