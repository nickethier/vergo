import Contract

-- The search looks at the characters of a row that are a multiple of its stride
-- away from the first one.
private theorem stride (c first step : Nat) (h : c < 65536) (low : first ≤ c) (small : step < 65536) :
    ((BitVec.ofNat 16 c - BitVec.ofNat 16 first) % BitVec.ofNat 16 step = 0#16) ↔ (c - first) % step = 0 := by
  have same : (65536 - first + c) % 65536 = c - first := by omega
  rw [← BitVec.toNat_inj]
  simp [BitVec.toNat_umod, BitVec.toNat_sub, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt low h), same]

/-- What one visit does with the row from first to last. -/
private def visit (c first last step : Nat) (next : Int) : Callee0.Callee0.Callee0.Step :=
  if c < first then .done false
  else if c ≤ last then .done (decide ((c - first) % step = 0)) else .next next

private theorem row0 (c : Nat) (h : c < 65536) :
    Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) (-1) = visit c 160 5760 5600 0 := by
  simp [Callee0.Callee0.Callee0.step, visit, BitVec.lt_def, BitVec.le_def, Nat.mod_eq_of_lt h]
  split
  · rfl
  · rw [decide_eq_decide.mpr (stride c 160 5600 h (by omega) (by decide))]
private theorem row1 (c : Nat) (h : c < 65536) :
    Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) 0 = visit c 8192 8202 1 1 := by
  simp [Callee0.Callee0.Callee0.step, visit, BitVec.lt_def, BitVec.le_def, Nat.mod_eq_of_lt h, Nat.mod_one]
private theorem row2 (c : Nat) (h : c < 65536) :
    Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) 1 = visit c 8232 8233 1 2 := by
  simp [Callee0.Callee0.Callee0.step, visit, BitVec.lt_def, BitVec.le_def, Nat.mod_eq_of_lt h, Nat.mod_one]
private theorem row3 (c : Nat) (h : c < 65536) :
    Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) 2 = visit c 8239 8287 48 3 := by
  simp [Callee0.Callee0.Callee0.step, visit, BitVec.lt_def, BitVec.le_def, Nat.mod_eq_of_lt h]
  split
  · rfl
  · rw [decide_eq_decide.mpr (stride c 8239 48 h (by omega) (by decide))]
private theorem row4 (c : Nat) (h : c < 65536) :
    Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) 3 = visit c 12288 12288 1 4 := by
  simp [Callee0.Callee0.Callee0.step, visit, BitVec.lt_def, BitVec.le_def, Nat.mod_eq_of_lt h, Nat.mod_one]
private theorem last (c : Nat) : Callee0.Callee0.Callee0.step (BitVec.ofNat 16 c) 4 = .done false := by
  simp [Callee0.Callee0.Callee0.step]

private def Listed (c : Nat) : Prop :=
  c = 160 ∨ c = 5760 ∨ 8192 ≤ c ∧ c ≤ 8202 ∨ c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288

private theorem search (c k : Nat) (h : c < 65536) :
    ∃ hit, Callee0.Callee0.Callee0.implementation (BitVec.ofNat 16 c) (k + 6) = .done hit ∧
      (hit = true ↔ Listed c) := by
  simp only [Callee0.Callee0.Callee0.implementation, Callee0.Callee0.Callee0.entry,
    Callee0.Callee0.Callee0.run, row0 c h, visit]
  by_cases a : c < 160
  · exact ⟨false, by simp only [a, if_true], by simp [Listed]; omega⟩
  by_cases b : c ≤ 5760
  · exact ⟨_, by simp only [a, b, if_true, if_false]; rfl, by simp only [Listed, decide_eq_true_eq]; omega⟩
  simp only [a, b, if_false, row1 c h, visit]
  by_cases a : c < 8192
  · exact ⟨false, by simp only [a, if_true], by simp [Listed]; omega⟩
  by_cases b : c ≤ 8202
  · exact ⟨_, by simp only [a, b, if_true, if_false]; rfl, by simp only [Listed, decide_eq_true_eq]; omega⟩
  simp only [a, b, if_false, row2 c h, visit]
  by_cases a : c < 8232
  · exact ⟨false, by simp only [a, if_true], by simp [Listed]; omega⟩
  by_cases b : c ≤ 8233
  · exact ⟨_, by simp only [a, b, if_true, if_false]; rfl, by simp only [Listed, decide_eq_true_eq]; omega⟩
  simp only [a, b, if_false, row3 c h, visit]
  by_cases a : c < 8239
  · exact ⟨false, by simp only [a, if_true], by simp [Listed]; omega⟩
  by_cases b : c ≤ 8287
  · exact ⟨_, by simp only [a, b, if_true, if_false]; rfl, by simp only [Listed, decide_eq_true_eq]; omega⟩
  simp only [a, b, if_false, row4 c h, visit]
  by_cases a : c < 12288
  · exact ⟨false, by simp only [a, if_true], by simp [Listed]; omega⟩
  by_cases b : c ≤ 12288
  · exact ⟨_, by simp only [a, b, if_true, if_false]; rfl, by simp only [Listed, decide_eq_true_eq]; omega⟩
  simp only [a, b, if_false, last]
  exact ⟨false, rfl, by simp [Listed]; omega⟩

theorem proved : Contract := by
  intro r fuel low high enough
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le low
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by omega⟩
  have small : n < 2147483648 := by omega
  -- Go compares the character with a list of its own up to 255.
  suffices found : ∃ hit, Callee0.implementation n (k + 6) = .done hit ∧ (hit = true ↔ _) by
    obtain ⟨hit, result, same⟩ := found
    rw [implementation, result]
    exact congrArg Step.done (Bool.eq_iff_iff.mpr (same.trans (decide_eq_true_iff).symm))
  by_cases latin : n ≤ 255
  · have latin' : BitVec.ofInt 32 (n : Int) ≤ 255 := by simp [BitVec.le_def]; omega
    rw [Callee0.implementation, if_pos latin']
    refine ⟨decide (9 ≤ n ∧ n ≤ 13 ∨ n = 32 ∨ n = 133 ∨ n = 160), ?_, ?_⟩
    · repeat' split
      all_goals
        refine congrArg Callee0.Step.done (Eq.symm ?_)
        simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        omega
    rw [decide_eq_true_eq]
    omega
  · have latin' : ¬ BitVec.ofInt 32 (n : Int) ≤ 255 := by simp [BitVec.le_def]; omega
    rw [Callee0.implementation, if_neg latin', Callee0.Callee0.implementation]
    by_cases bound : n ≤ 12288
    · obtain ⟨hit, result, same⟩ := search n k (by omega)
      refine ⟨hit, ?_, ?_⟩
      · rw [if_pos (by simp [BitVec.le_def]; omega), BitVec.ofInt_natCast, result]
        rfl
      · rw [same, Listed]
        omega
    · refine ⟨false, ?_, ?_⟩
      · rw [if_neg (by simp [BitVec.le_def]; omega)]
        rfl
      · simp
        omega
