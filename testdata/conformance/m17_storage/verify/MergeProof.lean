import Contract
-- Choosing the right head on ties is the non-strict merge with inputs swapped.
private theorem mergeFlip (xs ys : List Nat) :
    xs.merge ys (fun a b => decide (a < b)) =
      ys.merge xs (fun a b => decide (a ≤ b)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    induction ys with
    | nil => simp
    | cons b ys jh =>
      rw [List.cons_merge_cons, List.cons_merge_cons]
      by_cases h : a < b
      · simp [h, Nat.not_le.mpr h, ih]
      · simp [h, Nat.le_of_not_gt h, jh]

private theorem mergeSorted (xs ys : List Nat)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (xs.merge ys (fun a b => decide (a < b))).Pairwise (· ≤ ·) := by
  rw [mergeFlip]
  simpa using List.sorted_merge (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) ys xs (by simpa using hy) (by simpa using hx)

private theorem mergePerm (xs ys : List Nat) :
    (xs.merge ys (fun a b => decide (a < b))).Perm (xs ++ ys) :=
  List.merge_perm_append _

set_option maxHeartbeats 2000000

private theorem loop (grow : Storage.Grow) (x y : Window) (n : Nat)
    (a b : Window) (acc spare : List Nat)
    (hf : a.data.length + b.data.length < n)
    (hs : spare.length = a.data.length + b.data.length)
    (hb : acc.length + spare.length < storageLimit) :
    Storage.run (implementationStep grow x y) n (some (.inr [a,b,⟨acc,spare,0,0⟩])) =
    some ⟨acc ++ a.data.merge b.data (fun i j => decide (i < j)), [], 0, 0⟩ := by
  induction n generalizing a b acc spare with
  | zero => omega
  | succ n ih =>
    rcases a with ⟨as,at',ao,ai⟩
    rcases b with ⟨bs,bt,bo,bi⟩
    simp only at hf hs
    rw [Storage.run]
    cases as with
    | nil =>
      simp at hs
      simp [implementationStep, Storage.eq, Storage.len, hb, Storage.extend,
        ← hs, Storage.run]
    | cons a as =>
      cases bs with
      | nil =>
        simp at hs
        rw [hs] at hb
        simp [implementationStep, Storage.eq, Storage.len, hb, Storage.extend,
          hs, Storage.run]
      | cons b bs =>
        simp only [List.length_cons] at hf hs
        have hk : acc.length + 1 < storageLimit := by omega
        have hm : 1 ≤ spare.length := by omega
        have ha : 1 ≤ as.length + 1 + at'.length := by omega
        have hc : 1 ≤ bs.length + 1 + bt.length := by omega
        rw [List.cons_merge_cons]
        by_cases h : a < b
        · simp [implementationStep, Storage.eq, Storage.len, Storage.head, Storage.lt,
            Storage.cap, Storage.window, Storage.extend, hk, hm, h, ha, List.take_append_of_le_length]
          rw [ih _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)]
          simp
        · simp [implementationStep, Storage.eq, Storage.len, Storage.head, Storage.lt,
            Storage.cap, Storage.window, Storage.extend, hk, hm, h, hc, List.take_append_of_le_length]
          rw [ih _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)]
          simp

theorem proved : Contract := by
  intro grow x y h
  refine ⟨?_, mergePerm _ _, mergeSorted _ _⟩
  simpa [implementation, Storage.len, Storage.alloc, Storage.borrow, h, Nat.add_eq] using
    loop grow x y (1 + x.data.length + y.data.length) (Storage.borrow x 1)
      (Storage.borrow y 2) [] (List.replicate (x.data.length + y.data.length) 0)
      (by simp [Storage.borrow]) (by simp [Storage.borrow]) (by simpa using h)
