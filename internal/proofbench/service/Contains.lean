-- Go string equality compares bytes, including embedded NUL and invalid UTF-8.
namespace ContainsRange

abbrev Bytes := List UInt8

def loop (s : Bytes) : List Bytes → Bool
  | [] => false
  | x :: rest => if x = s then true else loop s rest

-- On each continuing path the prefix contains no match, so the suffix
-- answers the original membership question.
def inv (xs : List Bytes) (s : Bytes) (rest : List Bytes) : Prop :=
  s ∈ xs ↔ s ∈ rest

theorem init (xs : List Bytes) (s : Bytes) : inv xs s xs := Iff.rfl

theorem step (xs : List Bytes) (s x : Bytes) (rest : List Bytes)
    (h : inv xs s (x :: rest)) (miss : x ≠ s) :
    inv xs s rest ∧ rest.length < (x :: rest).length := by
  refine ⟨h.trans ?_, Nat.lt_succ_self _⟩
  simp [Ne.symm miss]

theorem hit (xs : List Bytes) (s x : Bytes) (rest : List Bytes)
    (h : inv xs s (x :: rest)) (eq : x = s) : s ∈ xs :=
  h.mpr (List.mem_cons.mpr (.inl eq.symm))

theorem exit (xs : List Bytes) (s : Bytes) (h : inv xs s []) : s ∉ xs :=
  fun found => List.not_mem_nil (h.mp found)

theorem finish (xs : List Bytes) (s : Bytes) (rest : List Bytes) (h : inv xs s rest) :
    loop s rest = true ↔ s ∈ xs := by
  induction rest with
  | nil => simp [loop, exit xs s h]
  | cons x rest ih =>
    rw [loop]
    split
    · rename_i eq
      simp [hit xs s x rest h eq]
    · rename_i miss
      exact ih (step xs s x rest h miss).1

end ContainsRange

open ContainsRange

-- Pattern matching guards the rule's xs[0] read on the nonempty path.
def containsProbe (xs : List (List UInt8)) (s : List UInt8) : Bool × Bool :=
  (loop s xs, match xs with
              | [] => true
              | x :: _ => loop x xs)

theorem checked :
    (∀ xs s, inv xs s xs) ∧
    (∀ xs s x rest, inv xs s (x :: rest) → x ≠ s →
      inv xs s rest ∧ rest.length < (x :: rest).length) ∧
    (∀ xs s x rest, inv xs s (x :: rest) → x = s → s ∈ xs) ∧
    (∀ xs s, inv xs s [] → s ∉ xs) ∧
    (∀ xs s, ((containsProbe xs s).1 = true ↔ s ∈ xs) ∧
      (containsProbe xs s).2 = true) := by
  refine ⟨init, step, hit, exit, fun xs s => ⟨finish xs s xs (init xs s), ?_⟩⟩
  cases xs with
  | nil => rfl
  | cons x rest => exact (finish _ x _ (init (x :: rest) x)).mpr List.mem_cons_self

#print axioms checked
