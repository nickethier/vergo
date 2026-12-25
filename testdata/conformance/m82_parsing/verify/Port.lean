import Model

/-- The number that `digits` appends to `n` in base ten, unless a character is
not a digit or the number gets larger than 65535. -/
def number (n : Nat) : List (BitVec 8) → Option Nat
  | [] => some n
  | c :: rest =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ n * 10 + (c.toNat - 48) ≤ 65535 then
      number (n * 10 + (c.toNat - 48)) rest
    else none

-- Port accepts exactly the nonempty texts of digits up to 65535, returns the
-- number, and returns an error for every other text. It never panics.
def Contract : Prop :=
  ∀ (s : List (BitVec 8)) (fuel : Nat), s.length < 2147483648 → s.length < fuel →
    implementation s fuel =
      match s, number 0 s with
      | _ :: _, some n => .done n false
      | _, _ => .done 0 true
