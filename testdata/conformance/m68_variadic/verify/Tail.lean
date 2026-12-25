import Model

-- The extra arguments arrive in order. The sum wraps to eight bits.
def Contract : Prop := ∀ a b : BitVec 8, implementation a b = [b, a + b]
