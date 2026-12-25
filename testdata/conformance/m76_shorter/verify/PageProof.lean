import Contract

private theorem wrap {x : Int} (low : -2147483648 ≤ x) (high : x < 2147483648) :
    x.bmod 18446744073709551616 = x ∧ x.bmod 4294967296 = x := by
  constructor <;> exact Int.bmod_eq_of_le (by omega) (by omega)

theorem proved : Contract := by
  intro items offset limit bound small
  simp [implementation]
  by_cases h1 : offset < 0
  · simp [h1, show ¬ 0 ≤ offset by omega]
  by_cases h2 : limit < 0
  · simp [h1, h2, show ¬ 0 ≤ limit by omega]
  by_cases h3 : (items.length : Int) ≤ offset
  · simp [h1, h2, h3, List.drop_eq_nil_of_le (show items.length ≤ offset.toNat by omega)]
  simp only [wrap (x := items.length - offset) (by omega) (by omega)]
  by_cases h4 : limit < items.length - offset
  · simp [h1, h2, h3, h4, wrap (x := offset + limit) (by omega) (by omega), show 0 ≤ offset by omega,
      show 0 ≤ limit by omega, show offset ≤ offset + limit by omega, show offset + limit ≤ items.length by omega, List.drop_take,
      show (offset + limit).toNat - offset.toNat = limit.toNat by omega]
  · simp [h1, h2, h3, h4, show 0 ≤ offset by omega, show 0 ≤ limit by omega,
      show offset ≤ items.length by omega]
    exact (List.take_of_length_le (by simp; omega)).symm
