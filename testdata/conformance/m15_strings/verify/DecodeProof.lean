import Contract

private theorem eitherCase {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∨ q then x else y) = if p then x else if q then x else y := by
  by_cases h : p <;> simp [h]

private theorem bothCases {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases h : p <;> simp [h]

private theorem continuation (b : BitVec 8) : cont b = false ↔ ¬ (b &&& 192 = 128) := by
  revert b
  decide

-- Check each bit with kernel reduction, including the zero-extended high bits.
local macro "provePayload" : tactic => `(tactic| (
  unfold payload
  ext i hi
  iterate 32
    cases i
    · simp +decide
      repeat (rw [BitVec.getElem_append]; simp +decide)
    rename_i i
  omega))

private theorem two (a b : BitVec 8) :
    BitVec.setWidth 32 (a.extractLsb' 0 5 ++ payload b) =
    (a.setWidth 32 &&& 31) <<< 6 ||| b.setWidth 32 &&& 63 := by
  provePayload

private theorem three (a b c : BitVec 8) :
    BitVec.setWidth 32 (a.extractLsb' 0 4 ++ payload b ++ payload c) =
    (a.setWidth 32 &&& 15) <<< 12 ||| (b.setWidth 32 &&& 63) <<< 6 ||| c.setWidth 32 &&& 63 := by
  provePayload

private theorem four (a b c d : BitVec 8) :
    BitVec.setWidth 32 (a.extractLsb' 0 3 ++ payload b ++ payload c ++ payload d) =
    (a.setWidth 32 &&& 7) <<< 18 ||| (b.setWidth 32 &&& 63) <<< 12 |||
    (c.setWidth 32 &&& 63) <<< 6 ||| d.setWidth 32 &&& 63 := by
  provePayload

theorem proved : Contract := by
  intro s
  iterate 4
    cases s
    case nil =>
      simp [implementation, firstScalar, continuation, eitherCase, bothCases, two, three,
        apply_ite Vergo.Outcome.done]
    rename_i a s
  simp [implementation, firstScalar, continuation, eitherCase, bothCases, two, three, four, apply_ite Vergo.Outcome.done]
  generalize h : (s.length : Int) + 1 + 1 + 1 + 1 = n
  have hn : 4 ≤ n := by omega
  simp [show n ≠ 0 by omega,
    show 0 < n by omega, show 1 < n by omega, show 2 < n by omega, show 3 < n by omega,
    show ¬ n < 2 by omega, show ¬ n < 3 by omega, show ¬ n < 4 by omega]
