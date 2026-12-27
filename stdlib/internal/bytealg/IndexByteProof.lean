import Contract
open Vergo

theorem int_wrap (w : Nat) (x : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (high : x < Target.intLimit) :
    (BitVec.ofInt w x).toInt = x := by
  have fits : ((2 * Target.intLimit : Nat) : Int) ≤ (2 ^ w : Nat) := by exact_mod_cast fits
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- The loop reaches byte i only if no byte before it matches. -/
theorem index_loop (s : List (BitVec 8)) (c : BitVec 8) (small : s.length < Target.intLimit) (fuel i : Nat)
    (inside : i ≤ s.length) (clean : c ∉ s.take i) (enough : s.length - i < fuel) :
    run s c fuel i = .done (indexByte s c) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    by_cases more : i < s.length
    · rw [if_pos (by omega), if_pos (by omega), show (1 : Int) + i = (i + 1 : Nat) by omega,
        int_wrap _ (i + 1) (by decide) (by omega), Int.toNat_natCast, List.getElem?_eq_getElem more, Option.getD_some]
      by_cases found : c = s[i]
      · have hit : s.findIdx? (· == c) = some i := by
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨more, by simp [found], fun j low same => clean ?_⟩
          rw [← eq_of_beq same]
          exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_take_of_lt low, List.getElem?_eq_getElem (by omega)])
        rw [if_pos found, indexByte, hit]
      · rw [if_neg found]
        refine ih (i + 1) (by omega) ?_ (by omega)
        rw [List.take_succ, List.getElem?_eq_getElem more]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, clean, found, or_self, not_false_eq_true]
    · rw [List.take_of_length_le (by omega)] at clean
      have none : s.findIdx? (· == c) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x member
        exact beq_false_of_ne fun same => clean (same ▸ member)
      rw [if_neg (by omega), indexByte, none]

theorem proved : Contract := by
  intro s c fuel small enough
  exact index_loop s c small fuel 0 (by omega) (by simp) (by omega)
