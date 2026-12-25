/-- What the conversion of a floating-point number says. -/
theorem RuleFloat.FloatTO.ofFloatFROM_facts (a : BitVec FROM) :
    (TOINF < size (ofFloatFROM a) ↔ FROMINF < FloatFROM.size a) ∧
    (size (ofFloatFROM a) ≤ TOINF → (0 ≤ FloatFROM.rank a → 0 ≤ rank (ofFloatFROM a)) ∧
      (FloatFROM.rank a ≤ 0 → rank (ofFloatFROM a) ≤ 0)) := by
  have h := Float.convert_signed (f := Float.formatFROM) Float.goodTO a.toNat
  have e : (ofFloatFROM a).toNat = Float.convert Float.formatFROM Float.formatTO a.toNat := Nat.mod_eq_of_lt h.2.1
  rw [← e] at h
  obtain ⟨m, _, s⟩ := h
  have ra := FloatFROM.rank_cases a
  have r := rank_cases (ofFloatFROM a)
  have z := FloatFROM.rank_zero a
  have z' : a.toNat % FROMSIGN = 0 → (ofFloatFROM a).toNat % TOSIGN = 0 := fun h => by
    refine m.trans ?_
    show Float.convertSize Float.formatFROM Float.formatTO (a.toNat % FROMSIGN) = 0
    rw [h]; decide +kernel
  have n : TOINF < (ofFloatFROM a).toNat % TOSIGN ↔ FROMINF < a.toNat % FROMSIGN := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Float.convertSize_le (f := Float.formatFROM) (t := Float.formatTO) (x := a.toNat % FROMSIGN)
      by_cases c : a.toNat % FROMSIGN ≤ FROMINF
      · have := this c
        have m : (ofFloatFROM a).toNat % TOSIGN = _ := m
        rw [m] at h
        exact absurd h (Nat.not_lt.2 this)
      · omega
    · have m : (ofFloatFROM a).toNat % TOSIGN = Float.convertSize Float.formatFROM Float.formatTO (a.toNat % FROMSIGN) := m
      have h : Float.formatFROM.inf < a.toNat % FROMSIGN := h
      rw [m]; unfold Float.convertSize; rw [if_pos h]; decide
  have s : a.toNat % FROMSIGN ≤ FROMINF → ((ofFloatFROM a).toNat < TOSIGN ↔ a.toNat < FROMSIGN) := s
  unfold size FloatFROM.size
  exact ⟨by omega, fun k => ⟨by omega, by omega⟩⟩

theorem RuleFloat.FloatTO.ofFloatFROM_order (a b : BitVec FROM) (h : size (ofFloatFROM a) ≤ TOINF)
    (h' : size (ofFloatFROM b) ≤ TOINF) :
    (FloatFROM.size a ≤ FloatFROM.size b → size (ofFloatFROM a) ≤ size (ofFloatFROM b)) ∧
    (FloatFROM.size b ≤ FloatFROM.size a → size (ofFloatFROM b) ≤ size (ofFloatFROM a)) := by
  have at_ (a : BitVec FROM) : size (ofFloatFROM a) =
      (Float.convertSize Float.formatFROM Float.formatTO (a.toNat % FROMSIGN) : Nat) := by
    have h := Float.convert_signed (f := Float.formatFROM) Float.goodTO a.toNat
    have e : (ofFloatFROM a).toNat = Float.convert Float.formatFROM Float.formatTO a.toNat := Nat.mod_eq_of_lt h.2.1
    unfold size
    rw [e]
    exact congrArg Int.ofNat h.1
  have na := (ofFloatFROM_facts a).1
  have nb := (ofFloatFROM_facts b).1
  have la : FloatFROM.size a ≤ FROMINF := by omega
  have lb : FloatFROM.size b ≤ FROMINF := by omega
  rw [at_, at_]
  unfold FloatFROM.size at *
  exact ⟨fun k => Int.ofNat_le.2 (Float.convertSize_mono Float.goodFROM Float.goodTO (Int.ofNat_le.1 k) (Int.ofNat_le.1 lb)),
    fun k => Int.ofNat_le.2 (Float.convertSize_mono Float.goodFROM Float.goodTO (Int.ofNat_le.1 k) (Int.ofNat_le.1 la))⟩
