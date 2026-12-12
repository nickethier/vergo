import Std

namespace M4.BitsLen

/-- Unsigned bit length, with Go's zero convention. -/
def width (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

def widthBounds (x n : Nat) : Prop :=
  (x = 0 ∧ n = 0) ∨ (x ≠ 0 ∧ 0 < n ∧ 2 ^ (n - 1) ≤ x ∧ x < 2 ^ n)

instance (x n : Nat) : Decidable (widthBounds x n) := by unfold widthBounds; infer_instance

/-- A finite byte table implements bit length if every entry satisfies the
    defining power bounds. This check reduces in the kernel, without native axioms. -/
theorem table_width {table : List Nat}
    (checked : (List.range 256).all (fun q => decide (widthBounds q (table[q]?.getD 0))) = true)
    {q : Nat} (hq : q < 256) : table[q % 256]?.getD 0 = width q := by
  rw [Nat.mod_eq_of_lt hq]
  have h := of_decide_eq_true (List.all_eq_true.mp checked q (List.mem_range.mpr hq))
  rcases h with ⟨rfl, zero⟩ | ⟨pos, npos, low, high⟩
  · simpa [width] using zero
  · have l := (Nat.le_log2 pos).2 low
    have u := (Nat.log2_lt pos).2 high
    simp only [width, if_neg pos]
    omega

theorem width_lt {x k : Nat} (hx : x ≠ 0) (h : x < 2 ^ (k - 1)) : width x < k := by
  have := (Nat.log2_lt hx).2 h
  simp only [width, if_neg hx]
  omega

theorem width_shift (x k : Nat) (h : 2 ^ k ≤ x) :
    width x = k + width (x / 2 ^ k) := by
  have p : 0 < 2 ^ k := Nat.two_pow_pos _
  have q : x / 2 ^ k ≠ 0 := by
    have : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le p).2 (by simpa using h)
    omega
  have hx : x ≠ 0 := by omega
  have low : k + (x / 2 ^ k).log2 ≤ x.log2 := by
    apply (Nat.le_log2 hx).2
    rw [Nat.pow_add]
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le p).1
    exact Nat.log2_self_le q
  have high : x.log2 < k + (x / 2 ^ k).log2 + 1 := by
    apply (Nat.log2_lt hx).2
    rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm (2 ^ k)]
    exact (Nat.div_lt_iff_lt_mul p).1 (Nat.lt_log2_self)
  simp only [width, if_neg q, if_neg hx]
  omega

theorem modulus_bounds {x k : Nat} (hx : x ≠ 0) (h : width x < k) :
    x < 2 ^ width x ∧ 2 ^ width x ≤ 2 * x ∧ 2 ^ width x ≤ 2 ^ (k - 1) := by
  have upper := Nat.lt_log2_self (n := x)
  have lower := Nat.log2_self_le hx
  have step : 2 ^ width x = 2 * 2 ^ x.log2 := by
    simp [width, hx, Nat.pow_succ, Nat.mul_comm]
  exact ⟨by simpa [width, hx] using upper, by omega,
    Nat.pow_le_pow_right (by decide) (by omega)⟩

end M4.BitsLen
