namespace UnicodeScalar

-- Unicode scalar values exclude the UTF-16 surrogate code points.
def surrogate (r : Int) : Prop := 0xD800 ≤ r ∧ r ≤ 0xDFFF

instance (r : Int) : Decidable (surrogate r) :=
  inferInstanceAs (Decidable (0xD800 ≤ r ∧ r ≤ 0xDFFF))

def scalar (r : Int) : Prop := (0 ≤ r ∧ r ≤ 0x10FFFF) ∧ ¬ surrogate r

instance (r : Int) : Decidable (scalar r) :=
  inferInstanceAs (Decidable ((0 ≤ r ∧ r ≤ 0x10FFFF) ∧ ¬ surrogate r))

end UnicodeScalar
