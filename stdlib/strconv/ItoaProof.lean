import Contract
open Contract

-- Itoa calls FormatInt, which calls the function with this model. Its code
-- differs between Go 1.26 and Go 1.27, and an int can have 32 or 64 bits.
theorem format_int (i : Int) (h : -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807) (fuel : Nat) (enough : 21 ≤ fuel) :
    Callee0.Callee0.implementation i fuel = .done (DecimalText.decimal i) := by
  revert i fuel
  first
    | decimal_go127 64 Callee0.Callee0
    | decimal_go127 32 Callee0.Callee0
    | decimal_go126 64 Callee0.Callee0
    | decimal_go126 32 Callee0.Callee0

theorem same_digits (fuel n : Nat) (rest : List (BitVec 8)) (enough : n < fuel) :
    DecimalText.digits fuel n rest = digits n ++ rest := by
  induction fuel generalizing n rest with
  | zero => omega
  | succ fuel ih =>
    rw [DecimalText.digits, digits]
    split
    · rfl
    · rw [ih _ _ (by omega), List.append_assoc]; rfl

theorem same_decimal (i : Int) : DecimalText.decimal i = decimal i := by
  rw [DecimalText.decimal, decimal, same_digits _ _ _ (by omega), List.append_nil]

theorem proved : Contract := by
  intro i low high
  refine ⟨21, fun fuel enough => ?_⟩
  unfold Target.intLimit at low high
  rw [implementation, Callee0.implementation, format_int i (by omega) fuel enough, ← same_decimal]
  rfl
