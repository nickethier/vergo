import Std
import SortKey

/- Sorting that keeps the order of elements with the same key, and the pieces of
the in-place merge that `slices.SortStableFunc` uses. -/
namespace StableSort
open SortKey (key keys)

/-- For every key, `ys` has the same elements with it as `xs`, in the same order. -/
def Stable (ys xs : List Nat) : Prop :=
  ∀ k, ys.filter (key · == k) = xs.filter (key · == k)

theorem Stable.refl (xs : List Nat) : Stable xs xs := fun _ => rfl

theorem Stable.trans {xs ys zs : List Nat} (h : Stable zs ys) (g : Stable ys xs) : Stable zs xs :=
  fun k => (h k).trans (g k)

theorem Stable.append {a b c d : List Nat} (h : Stable a b) (g : Stable c d) :
    Stable (a ++ c) (b ++ d) := by
  intro k; rw [List.filter_append, List.filter_append, h k, g k]

theorem Stable.perm {xs ys : List Nat} (h : Stable ys xs) : ys.Perm xs := by
  rw [List.perm_iff_count]
  intro x
  have own : (key x == key x) = true := by simp
  rw [← List.count_filter (p := (key · == key x)) (a := x) (l := ys) own, h (key x),
    List.count_filter (p := (key · == key x)) (a := x) own]

/-- Two blocks that share no key can change places. -/
theorem Stable.swap {a b : List Nat} (h : ∀ x ∈ a, ∀ y ∈ b, key x ≠ key y) :
    Stable (b ++ a) (a ++ b) := by
  intro k
  rw [List.filter_append, List.filter_append]
  by_cases some : ∃ x ∈ a, key x = k
  · obtain ⟨x, hx, rfl⟩ := some
    have none : b.filter (key · == key x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy e
      exact h x hx y hy (by simpa using e : key y = key x).symm
    rw [none, List.nil_append, List.append_nil]
  · have none : a.filter (key · == k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx e
      exact some ⟨x, hx, by simpa using e⟩
    rw [none, List.nil_append, List.append_nil]

/-- The elements from position `i` up to `j`. -/
def seg (xs : List Nat) (i j : Nat) : List Nat := (xs.drop i).take (j - i)

theorem getElem?_seg (xs : List Nat) (i j k : Nat) :
    (seg xs i j)[k]? = if k < j - i then xs[i + k]? else none := by
  simp [seg, List.getElem?_take, List.getElem?_drop]

theorem length_seg {xs : List Nat} {i j : Nat} (h : j ≤ xs.length) : (seg xs i j).length = j - i := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem seg_empty (xs : List Nat) {i j : Nat} (h : j ≤ i) : seg xs i j = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

theorem seg_append (xs : List Nat) {a m b : Nat} (h : a ≤ m) (g : m ≤ b) :
    seg xs a m ++ seg xs m b = seg xs a b := by
  have e : b - a = (m - a) + (b - m) := by omega
  have f : a + (m - a) = m := by omega
  rw [seg, seg, seg, e, List.take_add, List.drop_drop, f]

theorem split (xs : List Nat) {a b : Nat} (h : a ≤ b) : xs.take a ++ (seg xs a b ++ xs.drop b) = xs := by
  have f : a + (b - a) = b := by omega
  have e := List.take_append_drop (b - a) (xs.drop a)
  rw [List.drop_drop, f] at e
  rw [seg, e, List.take_append_drop]

theorem mem_seg {xs : List Nat} {a b x : Nat} (h : x ∈ seg xs a b) :
    ∃ i, a ≤ i ∧ i < b ∧ xs[i]? = some x := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  rw [getElem?_seg] at hk
  split at hk
  · exact ⟨a + k, by omega, by omega, hk⟩
  · cases hk

/-- The same elements around `[a, b)`, so a stable change of the whole is one of that part. -/
theorem Stable.inner {xs ys : List Nat} {a b : Nat} (h : a ≤ b) (whole : Stable ys xs)
    (before : ys.take a = xs.take a) (after : ys.drop b = xs.drop b) :
    Stable (seg ys a b) (seg xs a b) := by
  intro k
  have e := whole k
  rw [← split ys h, ← split xs h, before, after] at e
  simpa only [List.filter_append, List.append_cancel_left_eq, List.append_cancel_right_eq] using e

theorem Stable.outer {xs ys : List Nat} {a b : Nat} (h : a ≤ b)
    (part : Stable (seg ys a b) (seg xs a b))
    (before : ys.take a = xs.take a) (after : ys.drop b = xs.drop b) : Stable ys xs := by
  have e := (Stable.refl (xs.take a)).append (part.append (Stable.refl (xs.drop b)))
  rw [split xs h, ← before, ← after, split ys h] at e
  exact e

def keyAt (xs : List Nat) (i : Nat) : Nat := key (xs[i]?.getD 0)

def SortedOn (xs : List Nat) (a b : Nat) : Prop :=
  ∀ ⦃i j⦄, a ≤ i → i < j → j < b → keyAt xs i ≤ keyAt xs j

theorem SortedOn.le {xs : List Nat} {a b i j : Nat} (h : SortedOn xs a b) (hi : a ≤ i) (ij : i ≤ j)
    (hj : j < b) : keyAt xs i ≤ keyAt xs j := by
  rcases Nat.lt_or_eq_of_le ij with lt | rfl
  · exact h hi lt hj
  · exact Nat.le_refl _

theorem SortedOn.mono {xs : List Nat} {a b c d : Nat} (h : SortedOn xs a b) (hc : a ≤ c) (hd : d ≤ b) :
    SortedOn xs c d := fun _ _ hi ij hj => h (by omega) ij (by omega)

theorem SortedOn.congr {xs ys : List Nat} {a b : Nat} (h : SortedOn xs a b)
    (same : ∀ k, a ≤ k → k < b → ys[k]? = xs[k]?) : SortedOn ys a b := by
  intro i j hi ij hj
  rw [keyAt, keyAt, same i hi (by omega), same j (by omega) hj]
  exact h hi ij hj

theorem sortedOn_iff {xs : List Nat} {a b : Nat} (h : b ≤ xs.length) :
    (((keys xs).drop a).take (b - a)).Pairwise (· ≤ ·) ↔ SortedOn xs a b := by
  have read (k : Nat) (hk : k < xs.length) : (keys xs)[k]'(by simpa using hk) = keyAt xs k := by
    simp [keyAt, keys, List.getElem?_eq_getElem hk]
  rw [List.pairwise_iff_getElem]
  constructor
  · intro sorted i j hi ij hj
    have size : (((keys xs).drop a).take (b - a)).length = b - a := by
      simp only [List.length_take, List.length_drop, SortKey.length_keys]; omega
    have order := sorted (i - a) (j - a) (by omega) (by omega) (by omega)
    simp only [List.getElem_take, List.getElem_drop] at order
    have ei : a + (i - a) = i := by omega
    have ej : a + (j - a) = j := by omega
    simp only [ei, ej] at order
    rwa [read i (by omega), read j (by omega)] at order
  · intro sorted i j hi hj ij
    simp only [List.length_take, List.length_drop, SortKey.length_keys] at hi hj
    simp only [List.getElem_take, List.getElem_drop]
    rw [read _ (by omega), read _ (by omega)]
    exact sorted (by omega) (by omega) (by omega)

theorem take_of_same {xs ys : List Nat} {a : Nat} (h : ∀ k, k < a → ys[k]? = xs[k]?) : ys.take a = xs.take a := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take]
  split
  · exact h k (by assumption)
  · rfl

theorem drop_of_same {xs ys : List Nat} {b : Nat} (h : ∀ k, b ≤ k → ys[k]? = xs[k]?) : ys.drop b = xs.drop b := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_drop, List.getElem?_drop]
  exact h _ (by omega)

theorem same_of_take {xs ys : List Nat} {a k : Nat} (h : ys.take a = xs.take a) (hk : k < a) : ys[k]? = xs[k]? := by
  rw [← List.getElem?_take_of_lt hk, h, List.getElem?_take_of_lt hk]

theorem same_of_drop {xs ys : List Nat} {b k : Nat} (h : ys.drop b = xs.drop b) (hk : b ≤ k) : ys[k]? = xs[k]? := by
  have e : b + (k - b) = k := by omega
  rw [← e, ← List.getElem?_drop, h, List.getElem?_drop]

/-- The blocks `[s, m)` and `[m, e)` exchanged. -/
def rotated (xs : List Nat) (s m e : Nat) : List Nat :=
  xs.take s ++ (xs.drop m).take (e - m) ++ (xs.drop s).take (m - s) ++ xs.drop e

theorem getElem?_rotated {xs : List Nat} {s m e : Nat} (sm : s ≤ m) (me : m ≤ e) (fits : e ≤ xs.length) (k : Nat) :
    (rotated xs s m e)[k]? =
      if s ≤ k ∧ k < s + (e - m) then xs[k + (m - s)]?
      else if s + (e - m) ≤ k ∧ k < e then xs[k - (e - m)]? else xs[k]? := by
  have l1 : (xs.take s).length = s := by rw [List.length_take]; omega
  have l2 : ((xs.drop m).take (e - m)).length = e - m := by
    rw [List.length_take, List.length_drop]; omega
  have l3 : ((xs.drop s).take (m - s)).length = m - s := by
    rw [List.length_take, List.length_drop]; omega
  simp only [rotated, List.getElem?_append, List.length_append, l1, l2, l3, List.getElem?_take, List.getElem?_drop]
  by_cases h1 : k < s
  · rw [if_pos (by omega), if_pos (by omega), if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega)]
  by_cases h2 : k < s + (e - m)
  · rw [if_pos (by omega), if_pos h2, if_neg h1, if_pos (by omega), if_pos (by omega)]
    congr 1; omega
  by_cases h3 : k < e
  · rw [if_pos (by omega), if_neg h2, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega

theorem length_rotated {xs : List Nat} {s m e : Nat} (sm : s ≤ m) (me : m ≤ e) (fits : e ≤ xs.length) :
    (rotated xs s m e).length = xs.length := by
  simp only [rotated, List.length_append, List.length_take, List.length_drop]; omega

/-- Nothing moves if one of the blocks is empty. -/
theorem rotated_empty {xs : List Nat} {s m e : Nat} (sm : s ≤ m) (me : m ≤ e) (fits : e ≤ xs.length)
    (h : s = m ∨ m = e) : rotated xs s m e = xs := by
  apply List.ext_getElem?
  intro k
  rw [getElem?_rotated sm me fits]
  split
  · congr 1; omega
  · split
    · congr 1; omega
    · rfl

/-- Exchanging neighbouring blocks is stable if every element of the second has a
smaller key than every element of the first. -/
theorem stable_rotated {xs : List Nat} {s m e : Nat} (sm : s ≤ m) (me : m ≤ e)
    (moves : ∀ i j, s ≤ i → i < m → m ≤ j → j < e → keyAt xs j < keyAt xs i) : Stable (rotated xs s m e) xs := by
  have whole : xs.take s ++ (seg xs s m ++ seg xs m e ++ xs.drop e) = xs := by
    rw [seg_append xs sm me, split xs (by omega)]
  have parts : rotated xs s m e = xs.take s ++ (seg xs m e ++ seg xs s m ++ xs.drop e) := by
    simp only [rotated, seg, List.append_assoc]
  rw [parts]
  conv => arg 2; rw [← whole]
  refine (Stable.refl _).append (Stable.append (Stable.swap ?_) (Stable.refl _))
  intro x hx y hy
  obtain ⟨p, p1, p2, p3⟩ := mem_seg hx
  obtain ⟨q, q1, q2, q3⟩ := mem_seg hy
  have lt := moves p q p1 p2 q1 q2
  simp only [keyAt, p3, q3, Option.getD_some] at lt
  omega

theorem sorted_moved {xs ys : List Nat} {a b d : Nat} (h : SortedOn xs a b)
    {c e : Nat} (same : ∀ k, c ≤ k → k < e → ys[k]? = xs[k + d]? ∧ a ≤ k + d ∧ k + d < b) : SortedOn ys c e := by
  intro i j hi ij hj
  obtain ⟨e1, l1, _⟩ := same i hi (by omega)
  obtain ⟨e2, _, u2⟩ := same j (by omega) hj
  rw [keyAt, keyAt, e1, e2]
  exact h l1 (by omega) u2

/-- The cuts `s` and `e` leave two merges that do not depend on each other. -/
structure Cut (xs : List Nat) (a s m e b : Nat) : Prop where
  as : a ≤ s
  sm : s ≤ m
  me : m ≤ e
  eb : e ≤ b
  fits : b ≤ xs.length
  moves : ∀ i j, s ≤ i → i < m → m ≤ j → j < e → keyAt xs j < keyAt xs i
  stays : ∀ i j, a ≤ i → i < s → e ≤ j → j < b → keyAt xs i ≤ keyAt xs j

theorem Cut.left {xs : List Nat} {a s m e b : Nat} (c : Cut xs a s m e b) :
    seg (rotated xs s m e) a (s + (e - m)) = seg xs a s ++ seg xs m e := by
  have ⟨as, sm, me, eb, fits, _, _⟩ := c
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_append, length_seg (by omega), getElem?_seg, getElem?_seg, getElem?_seg,
    getElem?_rotated sm me (by omega)]
  by_cases h : k < s - a
  · rw [if_pos (by omega), if_pos h, if_pos h, if_neg (by omega), if_neg (by omega)]
  · rw [if_neg h]
    by_cases g : k < s + (e - m) - a
    · rw [if_pos g, if_pos (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg g, if_neg (by omega)]

theorem Cut.right {xs : List Nat} {a s m e b : Nat} (c : Cut xs a s m e b) :
    seg (rotated xs s m e) (s + (e - m)) b = seg xs s m ++ seg xs e b := by
  have ⟨as, sm, me, eb, fits, _, _⟩ := c
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_append, length_seg (by omega), getElem?_seg, getElem?_seg, getElem?_seg,
    getElem?_rotated sm me (by omega)]
  by_cases h : k < m - s
  · rw [if_pos (by omega), if_pos h, if_pos h, if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · rw [if_neg h]
    by_cases g : k < b - (s + (e - m))
    · rw [if_pos g, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg g, if_neg (by omega)]

/-- After the exchange there are two merges, each of two blocks in order. -/
theorem Cut.halves {xs : List Nat} {a s m e b : Nat} (c : Cut xs a s m e b)
    (first : SortedOn xs a m) (second : SortedOn xs m b) :
    SortedOn (rotated xs s m e) a s ∧ SortedOn (rotated xs s m e) s (s + (e - m)) ∧
    SortedOn (rotated xs s m e) (s + (e - m)) e ∧ SortedOn (rotated xs s m e) e b := by
  have ⟨as, sm, me, eb, fits, _, _⟩ := c
  have at' := getElem?_rotated sm me (show e ≤ xs.length by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (first.mono (Nat.le_refl a) sm).congr
    intro k h g; rw [at', if_neg (by omega), if_neg (by omega)]
  · apply sorted_moved (d := m - s) second
    intro k h g; rw [at', if_pos (by omega)]; exact ⟨rfl, by omega, by omega⟩
  · intro i j hi ij hj
    rw [keyAt, keyAt, at', at', if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    exact first (by omega) (by omega) (by omega)
  · apply (second.mono me (Nat.le_refl b)).congr
    intro k h g; rw [at', if_neg (by omega), if_neg (by omega)]

/-- Two blocks in order are in order together if their elements are. -/
theorem SortedOn.join {xs : List Nat} {a m b : Nat} (h : SortedOn xs a m) (g : SortedOn xs m b)
    (across : ∀ i j, a ≤ i → i < m → m ≤ j → j < b → keyAt xs i ≤ keyAt xs j) : SortedOn xs a b := by
  intro i j hi ij hj
  by_cases jm : j < m
  · exact h hi ij jm
  by_cases im : m ≤ i
  · exact g im ij hj
  · exact across i j hi (by omega) (by omega) hj

/-- `[a, b)` of `ys` has the elements of `xs` there, in order, and nothing else changed. -/
structure Merged (ys xs : List Nat) (a b : Nat) : Prop where
  before : ys.take a = xs.take a
  after : ys.drop b = xs.drop b
  sorted : SortedOn ys a b
  stable : Stable (seg ys a b) (seg xs a b)

theorem Merged.whole {ys xs : List Nat} {a b : Nat} (h : Merged ys xs a b) (ab : a ≤ b) : Stable ys xs :=
  h.stable.outer ab h.before h.after

theorem Merged.length {ys xs : List Nat} {a b : Nat} (h : Merged ys xs a b) (ab : a ≤ b) : ys.length = xs.length :=
  (h.whole ab).perm.length_eq

/-- A part that is in order already. -/
theorem Merged.refl {xs : List Nat} {a b : Nat} (h : SortedOn xs a b) : Merged xs xs a b :=
  ⟨rfl, rfl, h, Stable.refl _⟩

private theorem key_of {xs : List Nat} {i x : Nat} (h : xs[i]? = some x) : keyAt xs i = key x := by
  rw [keyAt, h]; rfl

/-- After the exchange, merging the two parts one after the other merges everything. -/
theorem Cut.finish {xs ys zs : List Nat} {a s m e b : Nat} (c : Cut xs a s m e b)
    (first : SortedOn xs a m) (second : SortedOn xs m b)
    (left : Merged ys (rotated xs s m e) a (s + (e - m)))
    (right : Merged zs ys (s + (e - m)) b) : Merged zs xs a b := by
  have ⟨as, sm, me, eb, fits, moves, stays⟩ := c
  let d := s + (e - m)
  have ad : a ≤ d := by omega
  have db : d ≤ b := by omega
  have sameL : seg zs a d = seg ys a d := by
    apply List.ext_getElem?
    intro k
    rw [getElem?_seg, getElem?_seg]
    split
    · exact same_of_take right.before (by omega)
    · rfl
  have sameR : seg ys d b = seg (rotated xs s m e) d b := by
    apply List.ext_getElem?
    intro k
    rw [getElem?_seg, getElem?_seg]
    split
    · exact same_of_drop left.after (by omega)
    · rfl
  have stableL : Stable (seg zs a d) (seg xs a s ++ seg xs m e) := by
    rw [sameL, ← c.left]; exact left.stable
  have stableR : Stable (seg zs d b) (seg xs s m ++ seg xs e b) := by
    rw [← c.right, ← sameR]; exact right.stable
  have size : zs.length = xs.length := by
    rw [right.length db, left.length ad, length_rotated sm me (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply take_of_same
    intro k hk
    rw [same_of_take right.before (by omega), same_of_take left.before hk, getElem?_rotated sm me (by omega),
      if_neg (by omega), if_neg (by omega)]
  · apply drop_of_same
    intro k hk
    rw [same_of_drop right.after hk, same_of_drop left.after (by omega), getElem?_rotated sm me (by omega),
      if_neg (by omega), if_neg (by omega)]
  · intro i j hi ij hj
    by_cases jd : j < d
    · have e1 := same_of_take right.before (k := i) (by omega)
      have e2 := same_of_take right.before (k := j) jd
      rw [keyAt, keyAt, e1, e2]
      exact left.sorted hi ij jd
    by_cases id : d ≤ i
    · exact right.sorted id ij hj
    have hx : zs[i]? = some zs[i] := List.getElem?_eq_getElem (by omega)
    have hy : zs[j]? = some zs[j] := List.getElem?_eq_getElem (by omega)
    have inL : zs[i] ∈ seg zs a d := by
      apply List.mem_iff_getElem?.mpr
      refine ⟨i - a, ?_⟩
      rw [getElem?_seg, if_pos (by omega), ← hx]; congr 1; omega
    have inR : zs[j] ∈ seg zs d b := by
      apply List.mem_iff_getElem?.mpr
      refine ⟨j - d, ?_⟩
      rw [getElem?_seg, if_pos (by omega), ← hy]; congr 1; omega
    rw [key_of hx, key_of hy]
    rcases List.mem_append.mp (stableL.perm.mem_iff.mp inL) with hl | hl <;>
      rcases List.mem_append.mp (stableR.perm.mem_iff.mp inR) with hr | hr <;>
      obtain ⟨p, p1, p2, p3⟩ := mem_seg hl <;> obtain ⟨q, q1, q2, q3⟩ := mem_seg hr <;>
      rw [← key_of p3, ← key_of q3]
    · exact first p1 (by omega) q2
    · exact stays p q p1 p2 q1 q2
    · exact Nat.le_of_lt (moves q p q1 q2 p1 p2)
    · exact second p1 (by omega) q2
  · rw [← seg_append zs ad db, ← seg_append xs (show a ≤ m by omega) (show m ≤ b by omega),
      ← seg_append xs as sm, ← seg_append xs me eb]
    refine (stableL.append stableR).trans ?_
    rw [List.append_assoc, List.append_assoc]
    refine (Stable.refl _).append ?_
    rw [← List.append_assoc, ← List.append_assoc]
    refine Stable.append (Stable.swap ?_) (Stable.refl _)
    intro x hx y hy
    obtain ⟨p, p1, p2, p3⟩ := mem_seg hx
    obtain ⟨q, q1, q2, q3⟩ := mem_seg hy
    have lt := moves p q p1 p2 q1 q2
    rw [key_of p3, key_of q3] at lt
    omega

end StableSort
