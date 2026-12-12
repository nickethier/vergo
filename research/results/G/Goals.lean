theorem capacity_ok (c u r : Word) :
    run (args c u r) extracted = .flag true ↔ capacity c u r := by
  exact fits_direct c u r

theorem sum_ok (n : Fin 256) : sumExtracted n = Sum8.pre n.val % 256 :=
  (Sum8.total n.val).2

theorem move_ok (a b n : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (hn : n < 18446744073709551616) :
    transfer a b n = (if n ≤ a ∧ b+n < 18446744073709551616 then
      (a-n,b+n,true) else (a,b,false)) := by
  unfold transfer
  split <;> split <;> try rfl
  all_goals first | omega | (congr 1 <;> first | omega | (congr 1 <;> omega))

def migrate (a b : Nat) : List Word → Nat × Nat
  | [] => (a,b)
  | n::ns =>
    let q := transfer a b n.val
    migrate q.1 q.2.1 ns

theorem conserved (ns : List Word) (a b : Nat)
    (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    (migrate a b ns).1 + (migrate a b ns).2 = a+b := by
  induction ns generalizing a b with
  | nil => rfl
  | cons n ns ih =>
    simp only [migrate, move_ok a b n.val ha hb n.isLt]
    split
    · rw [ih (a-n.val) (b+n.val) (by omega) (by omega)]
      omega
    · exact ih a b ha hb
#print axioms capacity_ok
#print axioms sum_ok
#print axioms move_ok
#print axioms conserved
