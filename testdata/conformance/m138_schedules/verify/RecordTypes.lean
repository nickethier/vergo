import Model

-- The numbers of the bits of b that are set, from the highest one.
def types (b : BitVec 8) : List (BitVec 16) :=
  (List.range 8).filterMap fun i => if b.getMsbD i then some (BitVec.ofNat 16 i) else none

-- A group with one byte has a type for each bit, and the byte cannot be zero.
def Contract : Prop :=
  ∀ b : BitVec 8, ∃ fuel, implementation [0, 1, b] fuel = .done (types b) (b ≠ 0)
