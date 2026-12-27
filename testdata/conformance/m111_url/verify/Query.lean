import Model

-- A few bytes of each kind: control characters, punctuation, digits, letters and
-- parts of longer characters. The rules about net/url cover every text.
def bytes : List (BitVec 8) := [0, 32, 35, 37, 38, 43, 47, 48, 61, 63, 64, 97, 126, 195]

-- Each of them becomes "?q=" and a text without a space, "&", "=", "#", "+" or "/",
-- except that a space becomes "+".
def Contract : Prop :=
  ∀ b ∈ bytes, ∃ fuel s, implementation [b] fuel = .done ([63, 113, 61] ++ s) ∧ s ≠ [] ∧
    (∀ c ∈ s, c ∉ ([32, 38, 61, 35, 47] : List (BitVec 8))) ∧ (43 ∈ s ↔ b = 32)
