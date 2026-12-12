import Partition

namespace M4.Heap

open M4.Partition (read swap length_swap swap_perm swap_read_left swap_read_right swap_read_other)

def left (k : Nat) : Nat := 2 * k + 1

def Child (k c : Nat) : Prop := c = left k ∨ c = left k + 1

theorem child_gt {k c : Nat} (edge : Child k c) : k < c := by
  unfold Child left at edge
  omega

theorem parent_unique {k j c : Nat} (a : Child k c) (b : Child j c) : k = j := by
  unfold Child left at a b
  omega

def value (xs : List Nat) (first k : Nat) : Nat := read xs (first + k)

def Below (xs : List Nat) (lo hi first : Nat) : Prop :=
  ∀ k c, lo < k → k < hi → Child k c → c < hi → value xs first c ≤ value xs first k

def HeapAt (xs : List Nat) (lo hi first : Nat) : Prop :=
  ∀ k c, lo ≤ k → k < hi → Child k c → c < hi → value xs first c ≤ value xs first k

/-- Only edges out of `root` may be broken. The incoming edge's parent
also dominates the root's children, so promoting either child is safe. -/
structure Repair (xs : List Nat) (lo hi first root : Nat) : Prop where
  edges : ∀ k c, lo ≤ k → k ≠ root → Child k c → c < hi → value xs first c ≤ value xs first k
  bridge : ∀ k c, lo ≤ k → Child k root → Child root c → c < hi → value xs first c ≤ value xs first k

theorem Repair.init {xs : List Nat} {lo hi first : Nat} (h : Below xs lo hi first) :
    Repair xs lo hi first lo := by
  constructor
  · intro k c hk ne edge hc
    have := child_gt edge
    exact h k c (by omega) (by omega) edge hc
  · intro k c hk edge
    have := child_gt edge
    omega

theorem Repair.finish {xs : List Nat} {lo hi first root : Nat}
    (inv : Repair xs lo hi first root)
    (fixed : ∀ c, Child root c → c < hi → value xs first c ≤ value xs first root) :
    HeapAt xs lo hi first := by
  intro k c hk _ edge hc
  by_cases eq : k = root
  · subst k
    exact fixed c edge hc
  · exact inv.edges k c hk eq edge hc

theorem Repair.descend {xs : List Nat} {lo hi first root child : Nat}
    (inv : Repair xs lo hi first root) (hr : lo ≤ root) (fit : first + hi ≤ xs.length)
    (edge : Child root child) (hc : child < hi)
    (promote : value xs first root ≤ value xs first child)
    (best : ∀ c, Child root c → c < hi → value xs first c ≤ value xs first child) :
    Repair (swap xs (first + root) (first + child)) lo hi first child := by
  have advance := child_gt edge
  let ys := swap xs (first + root) (first + child)
  have up : value ys first root = value xs first child :=
    swap_read_left (by omega) (by omega)
  have down : value ys first child = value xs first root := swap_read_right (by omega)
  have same (k : Nat) (h₁ : k ≠ root) (h₂ : k ≠ child) :
      value ys first k = value xs first k := swap_read_other (by omega) (by omega)
  change Repair ys lo hi first child
  constructor
  · intro k c hk knc kc cb
    have growth := child_gt kc
    by_cases kr : k = root
    · subst k
      rw [up]
      by_cases cc : c = child
      · subst c
        rwa [down]
      · rw [same c (by omega) cc]
        exact best c kc cb
    · rw [same k kr knc]
      by_cases cr : c = root
      · subst c
        rw [up]
        exact inv.bridge k child hk kc edge hc
      · have cc : c ≠ child := by
          intro eq
          subst c
          exact kr (parent_unique kc edge)
        rw [same c cr cc]
        exact inv.edges k c hk kr kc cb
  · intro k c _ kc cc cb
    have growth := child_gt cc
    have kr := parent_unique kc edge
    subst k
    rw [up, same c (by omega) (by omega)]
    exact inv.edges child c (by omega) (by omega) cc cb

end M4.Heap
