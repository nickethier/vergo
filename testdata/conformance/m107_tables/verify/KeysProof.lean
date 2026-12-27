import Contract

private abbrev Text := List (BitVec 8)

private instance : Std.Irrefl (fun x y : BitVec 8 => x < y) := ⟨BitVec.lt_irrefl⟩
private instance : Trans (fun x y : BitVec 8 => x < y) (fun x y : BitVec 8 => x < y) (fun x y : BitVec 8 => x < y) := ⟨BitVec.lt_trans⟩
private instance : Std.Antisymm (fun x y : BitVec 8 => ¬ x < y) :=
  ⟨fun _ _ h k => BitVec.le_antisymm (BitVec.not_lt.1 k) (BitVec.not_lt.1 h)⟩

private theorem total {a b : Text} (h : ¬ a ≤ b) : b ≤ a := by
  have less : b < a := Classical.not_not.1 h
  exact fun other => List.lt_irrefl a (List.lt_trans other less)

private theorem trans {a b c : Text} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  intro less
  by_cases same : b < c
  · exact h (List.lt_trans same less)
  · exact h (List.le_antisymm k same ▸ less)

private theorem mem_dedup {a : Text} : ∀ {l : List Text}, a ∈ l.eraseDups ↔ a ∈ l
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons, mem_dedup, List.mem_filter]
    by_cases h : a = b <;> simp [h]
termination_by l => l.length

private theorem once : ∀ l : List Text, l.eraseDups.Pairwise fun a b => ¬ a = b
  | [] => by simp
  | b :: l => by
    have : (l.filter fun c => !c == b).length < (b :: l).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons]
    refine List.pairwise_cons.2 ⟨fun x hx same => ?_, once _⟩
    have := (List.mem_filter.1 (mem_dedup.1 hx)).2
    simp [same] at this
termination_by l => l.length

private theorem lookup_key {key : Text} : ∀ {m : List (Text × Int)}, (∃ n, m.lookup key = some n) ↔ key ∈ m.map Prod.fst
  | [] => by simp
  | (name, n) :: m => by
    rw [List.lookup, List.map_cons, List.mem_cons]
    split
    · rename_i h; simp [eq_of_beq h]
    · rename_i h
      have : key ≠ name := by intro same; simp [same] at h
      simp [this, lookup_key]

theorem proved : Contract := by
  intro m
  have same := Vergo.Sort.sort_perm (fun a b : Text => decide (a ≤ b)) (m.map Prod.fst).eraseDups
  have order := Vergo.Sort.sort_ordered (fun a b : Text => decide (a ≤ b)) (m.map Prod.fst).eraseDups
    (fun a _ b _ h => decide_eq_true (total (of_decide_eq_false h)))
    (fun a _ b _ c _ h k => decide_eq_true (trans (of_decide_eq_true h) (of_decide_eq_true k)))
  refine ⟨fun key => ?_, ?_⟩
  · exact same.mem_iff.trans (mem_dedup.trans lookup_key.symm)
  · refine List.Pairwise.imp₂ (fun a b h k => ⟨of_decide_eq_true h, k⟩) order ?_
    exact (same.pairwise_iff fun differ equal => differ equal.symm).2 (once _)
