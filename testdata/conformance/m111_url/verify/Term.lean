import Model

-- A few bytes of each kind: control characters, punctuation, digits, letters and
-- parts of longer characters. The rules about net/url cover every text.
def bytes : List (BitVec 8) := [0, 32, 35, 37, 38, 43, 47, 48, 61, 63, 64, 97, 126, 195]

-- The upper case hexadecimal digit for a number below 16.
def digit (n : BitVec 8) : BitVec 8 := if n < 10 then 48 + n else 55 + n

-- The escape of each of them is read back, a plus sign is a space, and a percent sign
-- with one digit is an error.
def Contract : Prop :=
  ∃ fuel, (∀ b ∈ bytes, implementation [37, digit (b / 16), digit (b % 16)] fuel = .done [b] true) ∧
    implementation [97, 43, 98] fuel = .done [97, 32, 98] true ∧ implementation [37, 52] fuel = .done [] false
