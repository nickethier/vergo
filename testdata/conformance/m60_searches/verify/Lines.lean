import Model

def Contract : Prop := ∀ s : List (BitVec 8), implementation s = s.count 10
