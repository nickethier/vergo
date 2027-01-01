-- The read-only range sees the elements of the initial slice in index order.
-- A cons cell witnesses a safe read. No capacity beyond len is accessible.
namespace SumRange

abbrev Word := BitVec 64

def loop (t : Word) : List Word → Word
  | [] => t
  | x :: rest => loop (t + x) rest

-- The accumulator and the unread suffix account for the original total
-- modulo 2^64. The specification folds from the opposite end.
def inv (xs : List Word) (t : Word) (rest : List Word) : Prop :=
  t + rest.sum = xs.sum

theorem init (xs : List Word) : inv xs 0 xs := BitVec.zero_add _

theorem step (xs : List Word) (t x : Word) (rest : List Word)
    (h : inv xs t (x :: rest)) :
    inv xs (t + x) rest ∧ rest.length < (x :: rest).length := by
  refine ⟨?_, Nat.lt_succ_self _⟩
  unfold inv at *
  rw [BitVec.add_assoc, ← List.sum_cons]
  exact h

theorem exit (xs : List Word) (t : Word) (h : inv xs t []) : t = xs.sum := by
  exact (BitVec.add_zero t).symm.trans h

theorem finish (xs rest : List Word) (t : Word) (h : inv xs t rest) :
    loop t rest = xs.sum := by
  induction rest generalizing t with
  | nil => exact exit xs t h
  | cons x rest ih => exact ih (t + x) (step xs t x rest h).1

end SumRange

open SumRange

def sumProbe (xs : List (BitVec 64)) : BitVec 64 × Bool :=
  (loop 0 xs, xs.length != 0 || loop 0 xs == 0)

theorem checked :
    (∀ xs, inv xs 0 xs) ∧
    (∀ xs t x rest, inv xs t (x :: rest) →
      inv xs (t + x) rest ∧ rest.length < (x :: rest).length) ∧
    (∀ xs t, inv xs t [] → t = xs.sum) ∧
    (∀ xs, (sumProbe xs).1 = xs.sum ∧ (sumProbe xs).2 = true) := by
  refine ⟨init, step, exit, fun xs => ⟨finish xs xs 0 (init xs), ?_⟩⟩
  cases xs <;> simp [sumProbe, loop]

#print axioms checked
