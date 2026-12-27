import Contract
open Vergo

theorem int_wrap (w : Nat) (x : Nat) (fits : 2 * Target.intLimit ≤ 2 ^ w) (high : x < Target.intLimit) :
    (BitVec.ofInt w x).toInt = x := by
  have fits : ((2 * Target.intLimit : Nat) : Int) ≤ (2 ^ w : Nat) := by exact_mod_cast fits
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

/-- Before byte i, the loop has counted the matches among the first i bytes. -/
theorem count_loop (s : List (BitVec 8)) (c : BitVec 8) (small : s.length < Target.intLimit) (fuel i : Nat)
    (inside : i ≤ s.length) (enough : s.length - i < fuel) :
    run s c fuel ((s.take i).count c) i = .done (countByte s c) := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [run, step]
    by_cases more : i < s.length
    · have next := ih (i + 1) (by omega) (by omega)
      have few : (s.take i).count c ≤ i := Nat.le_trans List.count_le_length (by simp; omega)
      rw [List.take_succ, List.getElem?_eq_getElem more, Option.toList_some, List.count_append, List.count_singleton] at next
      rw [if_pos (by omega), if_pos (by omega), show (1 : Int) + i = (i + 1 : Nat) by omega,
        int_wrap _ (i + 1) (by decide) (by omega), Int.toNat_natCast, List.getElem?_eq_getElem more, Option.getD_some,
        show ∀ n : Nat, (1 : Int) + n = (n + 1 : Nat) by omega, int_wrap _ (_ + 1) (by decide) (by omega)]
      by_cases found : c = s[i]
      · rw [if_pos (by simp [found])] at next
        rw [if_pos found]
        exact next
      · rw [if_neg (by simpa using Ne.symm found)] at next
        rw [if_neg found]
        exact next
    · rw [if_neg (by omega), List.take_of_length_le (by omega)]
      rfl

theorem proved : Contract := by
  intro s c fuel small enough
  exact count_loop s c small fuel 0 (by omega) (by omega)
