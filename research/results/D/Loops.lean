import Std

-- Hand-normalized loop headers. Inputs are read-only. Index bounds below
-- justify the natural arithmetic on nonnegative amd64 indices.
namespace Lower

def mid (l h : Nat) := l + (h-l)/2

theorem safe {l h n : Nat} (a : l < h) (b : h ≤ n) (c : n < 2^63) :
    l ≤ mid l h ∧ mid l h < n ∧ h-l < 2^63 ∧ mid l h + 1 < 2^63 ∧
    h-(mid l h + 1) < h-l ∧ mid l h - l < h-l := by
  unfold mid
  omega

def search (p : Nat → Bool) (l h : Nat) : Nat :=
  if l < h then
    if p (mid l h) then search p (mid l h + 1) h
    else search p l (mid l h)
  else l
termination_by h-l
decreasing_by all_goals unfold mid; omega

inductive Runs (p : Nat → Bool) : Nat → Nat → Nat → Prop where
  | done {l h} : h ≤ l → Runs p l h l
  | right {l h r} : l < h → p (mid l h) = true →
      Runs p (mid l h + 1) h r → Runs p l h r
  | left {l h r} : l < h → p (mid l h) = false →
      Runs p l (mid l h) r → Runs p l h r

variable {p : Nat → Bool} {l h n : Nat}
def Sorted (p : Nat → Bool) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → p j = true → p i = true

structure Inv (p : Nat → Bool) (n l h : Nat) : Prop where
  ordered : l ≤ h
  bounded : h ≤ n
  pre : ∀ i, i < l → p i = true
  suffix : ∀ i, h ≤ i → i < n → p i = false

def Spec (p : Nat → Bool) (n r : Nat) := Inv p n r r

theorem start (p : Nat → Bool) (n : Nat) : Inv p n 0 n :=
  ⟨by omega, by omega, by intros; omega, by intros; omega⟩

theorem rightInv (s : Sorted p n) (a : Inv p n l h) (b : l < h)
    (c : p (mid l h) = true) : Inv p n (mid l h + 1) h := by
  have u := a.bounded
  have v : mid l h < h := by unfold mid; omega
  exact ⟨by omega, u, fun i hi => s i _ (by omega) (by omega) c, a.suffix⟩

theorem leftInv (s : Sorted p n) (a : Inv p n l h) (b : l < h)
    (c : p (mid l h) = false) : Inv p n l (mid l h) := by
  have u := a.bounded
  have v : l ≤ mid l h ∧ mid l h < h := by unfold mid; omega
  refine ⟨v.1, by omega, a.pre, ?_⟩
  intro i mi bound
  cases eq : p i with
  | false => rfl
  | true =>
    have contra := s _ _ mi bound eq
    rw [c] at contra
    contradiction

theorem direct {l h : Nat} (s : Sorted p n) (a : Inv p n l h) :
    ∃ r, Runs p l h r ∧ Spec p n r := by
  by_cases b : l < h
  · cases c : p (mid l h) with
    | true =>
      obtain ⟨r, path, post⟩ := direct s (rightInv s a b c)
      exact ⟨r, .right b c path, post⟩
    | false =>
      obtain ⟨r, path, post⟩ := direct s (leftInv s a b c)
      exact ⟨r, .left b c path, post⟩
  · have eq := Nat.le_antisymm a.ordered (Nat.le_of_not_lt b)
    subst h
    exact ⟨l, .done (Nat.le_refl _), a⟩
termination_by h-l
decreasing_by all_goals unfold mid; omega

theorem recursive {l h : Nat} (s : Sorted p n) (a : Inv p n l h) :
    Spec p n (search p l h) := by
  rw [search]
  split
  · rename_i b
    split
    · rename_i c
      exact recursive s (rightInv s a b c)
    · rename_i c
      exact recursive s (leftInv s a b (by simpa using c))
  · rename_i b
    have eq := Nat.le_antisymm a.ordered (Nat.le_of_not_lt b)
    subst h
    exact a
termination_by h-l
decreasing_by all_goals unfold mid; omega

theorem agree {r : Nat} (a : Runs p l h r) : search p l h = r := by
  induction a with
  | done b => rw [search]; simp [Nat.not_lt_of_ge b]
  | right b c _ ih => rw [search]; simp [b, c, ih]
  | left b c _ ih => rw [search]; simp [b, c, ih]

theorem total (s : Sorted p n) :
    Runs p 0 n (search p 0 n) ∧ Spec p n (search p 0 n) := by
  obtain ⟨r, path, _⟩ := direct s (start p n)
  exact ⟨by rw [agree path]; exact path, recursive s (start p n)⟩
#print axioms total
end Lower

namespace Sum8

def pre : Nat → Nat
  | 0 => 0
  | i+1 => pre i + i

def run (n i acc : Nat) : Nat :=
  if i < n then run n (i+1) ((acc + i) % 256) else acc
termination_by n-i
decreasing_by omega

inductive Runs (n : Nat) : Nat → Nat → Nat → Prop where
  | done {i a} : n ≤ i → Runs n i a a
  | step {i a r} : i < n → Runs n (i+1) ((a+i)%256) r → Runs n i a r

theorem bridge (i : Nat) : (pre i % 256 + i) % 256 = pre (i+1) % 256 := by
  rw [pre, Nat.mod_add_mod]

theorem direct (n i : Nat) (b : i ≤ n) :
    Runs n i (pre i % 256) (pre n % 256) := by
  by_cases h : i < n
  · apply Runs.step h
    rw [bridge]
    exact direct n (i+1) h
  · have eq : i = n := by omega
    subst i
    exact .done (Nat.le_refl _)
termination_by n-i
decreasing_by omega

theorem recursive (n i : Nat) (b : i ≤ n) :
    run n i (pre i % 256) = pre n % 256 := by
  rw [run]
  split
  · rename_i h
    rw [bridge]
    exact recursive n (i+1) h
  · have eq : i = n := by omega
    rw [eq]
termination_by n-i
decreasing_by omega

theorem total (n : Nat) : Runs n 0 0 (pre n % 256) ∧ run n 0 0 = pre n % 256 :=
  ⟨direct n 0 (Nat.zero_le _), recursive n 0 (Nat.zero_le _)⟩

theorem indexSafe (n i : Nat) (h : i < n) (w : n < 256) : i+1 < 256 := by omega
#print axioms total
end Sum8

namespace Lower
-- Cover every load on the unique search path, even on unsorted data.
def SafePath (p : Nat → Bool) (n l h : Nat) : Prop :=
  if l < h then
    mid l h < n ∧ h-l < 2^63 ∧ mid l h + 1 < 2^63 ∧
    if p (mid l h) then SafePath p n (mid l h + 1) h
    else SafePath p n l (mid l h)
  else True
termination_by h-l
decreasing_by all_goals unfold mid; omega

theorem allSafe (p : Nat → Bool) (n l h : Nat) (b : h ≤ n) (c : n < 2^63) :
    SafePath p n l h := by
  rw [SafePath]
  split
  · rename_i a
    obtain ⟨_, hm, gap, up, _, _⟩ := safe a b c
    refine ⟨hm, gap, up, ?_⟩
    split
    · exact allSafe p n _ h b c
    · exact allSafe p n l _ (Nat.le_of_lt hm) c
  · trivial
termination_by h-l
decreasing_by all_goals unfold mid; omega

def less (xs : Array UInt64) (k : UInt64) (i : Nat) : Bool :=
  decide ((xs[i]?.getD 0).toNat < k.toNat)

theorem lowerBound (xs : Array UInt64) (k : UInt64) (size : xs.size < 2^63)
    (ordered : ∀ i j : Nat, i ≤ j → j < xs.size →
      (xs[i]?.getD 0).toNat ≤ (xs[j]?.getD 0).toNat) :
    let r := search (less xs k) 0 xs.size
    SafePath (less xs k) xs.size 0 xs.size ∧ Runs (less xs k) 0 xs.size r ∧
    r ≤ xs.size ∧ (∀ i, i < r → (xs[i]?.getD 0).toNat < k.toNat) ∧
      (∀ i, r ≤ i → i < xs.size → k.toNat ≤ (xs[i]?.getD 0).toNat) := by
  have s : Sorted (less xs k) xs.size := by
    intro i j ij bound lt
    simp [less] at lt ⊢
    exact Nat.lt_of_le_of_lt (ordered i j ij bound) lt
  obtain ⟨path, post⟩ := total s
  refine ⟨allSafe _ _ _ _ (Nat.le_refl _) size, path, post.bounded, ?_, ?_⟩
  · intro i hi
    simpa [less] using post.pre i hi
  · intro i hi b
    have e := post.suffix i hi b
    simp [less] at e
    omega

#print axioms lowerBound
end Lower

namespace Sum8
theorem agree {n i a r : Nat} (h : Runs n i a r) : run n i a = r := by
  induction h with
  | done b => rw [run]; simp [Nat.not_lt_of_ge b]
  | step b _ ih => rw [run]; simp [b, ih]

theorem uint8 (n : UInt8) :
    run n.toNat 0 0 = pre n.toNat % 256 ∧
    (∀ i, i < n.toNat → i+1 < 256) :=
  ⟨(total _).2, fun i h => indexSafe _ i h n.toNat_lt⟩
#print axioms uint8
end Sum8
