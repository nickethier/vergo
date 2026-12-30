import Contract
open Contract

-- Proof.lean and LimitedProof.lean are the same up to the line "The reader".
-- readall_test.go checks it.

-- A number that fits an int survives the round trip through a machine word that
-- is at least as wide.
theorem fits {w : Nat} (x : Int) (wide : 2 * Target.intLimit ≤ 2 ^ w)
    (low : -(Target.intLimit : Int) ≤ x) (high : x < Target.intLimit) : (BitVec.ofInt w x).toInt = x := by
  have wide' : (2 * (Target.intLimit : Int)) ≤ ((2 ^ w : Nat) : Int) := by exact_mod_cast wide
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

macro "fit" x:term : tactic => `(tactic| (
  rewrite [fits $x ?_ (by omega) (by omega)]
  rotate_left
  · decide))

-- What ReadAll needs to know about Read. The reader is in the state j when it
-- has read s up to j. It starts at i.
def Reads {Reader : Type} (read : Reader → Int → Vergo.Outcome (List (BitVec 8) × GoRecords.«Error» × Reader))
    (s : List (BitVec 8)) (i : Nat) (state : Nat → Reader) : Prop :=
  (∀ j room : Nat, i ≤ j → j < s.length → 0 < room → room < Target.intLimit →
    read (state j) room = .done ((s.drop j).take room, ⟨0⟩, state (min (j + room) s.length))) ∧
  ∀ room : Int, read (state s.length) room = .done ([], ⟨1⟩, state s.length)

-- One pass of the loop, for each way that it can go.

section
variable (r : _) (caps chunks : List _) (b x : List (BitVec 8)) (c n f : Int) (e q : _)

theorem step_last (none : ∀ room, Callee0.Callee0.implementation q room = .done ([], ⟨1⟩, q)) :
    Callee0.step r caps false b c n [] f x e q = .done b ⟨0⟩ q := by
  unfold Callee0.step
  rw [none]
  simp [Vergo.Outcome.bindOr]

theorem step_join (none : ∀ room, Callee0.Callee0.implementation q room = .done ([], ⟨1⟩, q)) (some : chunks ≠ [])
    (low : 0 ≤ f) (total : f + b.length < Target.intLimit) :
    Callee0.step r caps false b c n chunks f x e q =
      .next true [] (-1) chunks.length chunks 0 b ⟨0⟩ q := by
  have some : ¬((chunks.length : Int) = 0) := by simpa using some
  unfold Callee0.step
  rw [none]
  dsimp only [Vergo.Outcome.bindOr]
  simp only [Bool.false_eq_true, if_false, List.append_nil, show (decide ((1 : BitVec 8) = 0)) = false from rfl,
    Bool.not_false, if_true, some]
  fit (f + b.length)
  rw [if_pos (by omega), if_pos (by omega)]
  rfl

-- What the block has after Read.
variable (s : List (BitVec 8)) (i : Nat) (state : Nat → _) (reads : Reads Callee0.Callee0.implementation s i state) (j room : Nat) (after : i ≤ j) (left : j < s.length) (some : 0 < room)
  (size : c = b.length + room) (high : c < Target.intLimit) (y : List (BitVec 8)) (block : b ++ (s.drop j).take room = y)

include reads after left some size high block in
theorem step_stay (full : ¬(16 * (c - y.length) < c - c % 16)) :
    Callee0.step r caps false b c n chunks f x e (state j) =
      .next false y c n chunks f [] ⟨0⟩ (state (min (j + room) s.length)) := by
  have most : y.length ≤ b.length + room := by rw [← block]; simp; omega
  have sixteenth : Int.tdiv c 16 = c / 16 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  unfold Callee0.step
  fit (c - b.length)
  rw [show c - (b.length : Int) = room by omega, reads.1 j room after left some (by omega)]
  dsimp only [Vergo.Outcome.bindOr]
  simp only [Bool.false_eq_true, if_false, block, decide_true, Bool.not_true, sixteenth]
  fit (c - y.length)
  fit (c / 16)
  rw [if_neg (show ¬(c - y.length < c / 16) by omega)]

include reads after left some size high block in
theorem step_move (full : 16 * (c - y.length) < c - c % 16) (known : ∀ c ∈ caps, c < (Target.intLimit : Int))
    (low : 0 ≤ f) (total : f + y.length < Target.intLimit) (count : chunks.length < Target.intLimit)
    (more : 0 ≤ n) (next : n + n / 2 < Target.intLimit) :
    ∃ c', n ≤ c' ∧ c' < Target.intLimit ∧ Callee0.step r caps false b c n chunks f x e (state j) =
      .next false [] c' (n + n / 2) (chunks ++ [y]) (f + y.length) [] ⟨0⟩ (state (min (j + room) s.length)) := by
  have most : y.length ≤ b.length + room := by rw [← block]; simp; omega
  have sixteenth : Int.tdiv c 16 = c / 16 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have half : Int.tdiv n 2 = n / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have last : ((chunks ++ [y]).length : Int) - 1 = chunks.length := by simp
  have empty : List.drop (Int.toNat 0) (List.take (Int.toNat 0) ([] ++ List.replicate (Int.toNat n) (0 : BitVec 8))) = [] := rfl
  unfold Callee0.step
  fit (c - b.length)
  rw [show c - (b.length : Int) = room by omega, reads.1 j room after left some (by omega)]
  dsimp only [Vergo.Outcome.bindOr]
  simp only [Bool.false_eq_true, if_false, block, decide_true, Bool.not_true, sixteenth, half, last, empty]
  fit (c - y.length)
  fit (c / 16)
  fit (n / 2)
  fit (n + n / 2)
  fit (f + y.length)
  fit (chunks.length)
  rw [if_pos (show c - y.length < c / 16 by omega), if_pos (show 0 ≤ n ∧ n ≤ n by omega), if_pos (by omega)]
  by_cases given : (chunks.length : Int) < caps.length
  · have inside := And.intro (Int.natCast_nonneg chunks.length) given
    rw [if_pos given, if_pos inside]
    by_cases larger : (caps[Int.toNat (chunks.length : Int)]?).getD 0 > n
    · refine ⟨_, Int.le_of_lt larger, ?_, by rw [if_pos larger, if_pos inside]⟩
      rw [Int.toNat_natCast, List.getElem?_eq_getElem (by omega)]
      exact known _ (List.getElem_mem _)
    · exact ⟨n, by omega, by omega, by rw [if_neg larger]⟩
  · exact ⟨n, by omega, by omega, by rw [if_neg given]⟩

end

-- The loop over the full blocks. It has already joined the first k of them.
theorem join (r : _) (caps : List Int) (chunks : List (List (BitVec 8))) (b : List (BitVec 8)) (q : _) (e : _)
    (count : chunks.length < Target.intLimit) :
    ∀ (fuel k : Nat) (out : List (BitVec 8)) (f : Int), k ≤ chunks.length → chunks.length - k < fuel →
      Callee0.run r caps fuel true out ((k : Int) - 1) chunks.length chunks f b e q =
        .done (out ++ (chunks.drop k).flatten ++ b) e q := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro k out f inside enough
    rw [Callee0.run, Callee0.step]
    rw [show 1 + ((k : Int) - 1) = k by omega]
    fit (k : Int)
    rw [if_pos rfl]
    by_cases more : k < chunks.length
    · rw [if_pos (by omega), if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem more, Option.getD_some]
      have := ih (k + 1) (out ++ chunks[k]) 0 (by omega) (by omega)
      rw [show ((k + 1 : Nat) : Int) - 1 = k by omega] at this
      dsimp only
      rw [this, List.drop_eq_getElem_cons more, List.flatten_cons]
      simp only [List.append_assoc]
    · rw [if_neg (by omega), List.drop_eq_nil_of_le (by omega)]
      simp

-- The loop that reads. The reader was at i at first, and is at j now. The full
-- blocks and b have all bytes in between. There is always room for one more byte, so
-- each Read gets something until the end.
--
-- The bound on n is why the size of the next block never overflows: a block is
-- full before the next one starts, so n stays well below what is already read.
theorem loop (r : _) (caps : List Int) (s : List (BitVec 8)) (i : Nat) (state : Nat → _) (reads : Reads Callee0.Callee0.implementation s i state)
    (short : s.length < Target.intLimit) (known : ∀ c ∈ caps, c < (Target.intLimit : Int)) :
    ∀ (fuel j : Nat) (b : List (BitVec 8)) (c n : Int) (chunks : List (List (BitVec 8))) (x : List (BitVec 8)) (e : _),
      i ≤ j → j ≤ s.length → chunks.flatten ++ b = (s.take j).drop i →
      256 ≤ c → c < Target.intLimit → b.length < c → 256 ≤ n → 30 * n ≤ 16 * chunks.flatten.length + 15 * c →
      chunks.length ≤ chunks.flatten.length → 2 * (s.length - j) + chunks.length + 2 ≤ fuel →
      Callee0.run r caps fuel false b c n chunks chunks.flatten.length x e (state j) =
        .done (s.drop i) ⟨0⟩ (state s.length) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro j b c n chunks x e after inside sofar c0 c1 free n0 n1 count enough
    have total : chunks.flatten.length + b.length = j - i := by
      have := congrArg List.length sofar
      simpa [Nat.min_eq_left inside] using this
    rw [Callee0.run]
    by_cases left : j < s.length
    · obtain ⟨room, size⟩ : ∃ room : Nat, c = b.length + room := ⟨(c - b.length).toNat, by omega⟩
      have got : (s.take (min (j + room) s.length)).drop i = (s.take j).drop i ++ (s.drop j).take room := by
        have more : s.take (min (j + room) s.length) = s.take j ++ (s.drop j).take room := by
          rw [← List.take_add]
          by_cases all : j + room ≤ s.length
          · rw [Nat.min_eq_left all]
          · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
        rw [more, List.drop_append_of_le_length (by simp; omega)]
      have added : (b ++ (s.drop j).take room).length = b.length + min room (s.length - j) := by simp
      generalize block : b ++ (s.drop j).take room = y at added
      have now : chunks.flatten ++ y = (s.take (min (j + room) s.length)).drop i := by
        rw [got, ← sofar, ← block, List.append_assoc]
      by_cases full : 16 * (c - y.length) < c - c % 16
      · obtain ⟨c', least, most, e⟩ := step_move r caps chunks b x c n chunks.flatten.length e s i state reads j room after left (by omega) size c1 y block
          full known (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [e]
        have flat : (chunks ++ [y]).flatten = chunks.flatten ++ y := by simp
        have := ih (min (j + room) s.length) [] c' (n + n / 2) (chunks ++ [y]) [] ⟨0⟩ (by omega) (by omega)
          (by rw [flat, List.append_nil, now]) (by omega) most (by simp; omega) (by omega)
          (by rw [flat, List.length_append]; omega) (by rw [flat, List.length_append, List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega)
        rw [flat, List.length_append] at this
        exact this
      · rw [step_stay r caps chunks b x c n _ e s i state reads j room after left (by omega) size c1 y block full]
        exact ih _ y c n chunks [] ⟨0⟩ (by omega) (by omega) now c0 c1 (by omega) n0 n1 count (by omega)
    · have done : j = s.length := by omega
      subst done
      rw [List.take_length] at sofar
      by_cases none : chunks = []
      · subst none
        rw [step_last r caps b x c n _ e _ reads.2]
        simpa using sofar
      · rw [step_join r caps chunks b x c n _ e _ reads.2 none (by omega) (by omega)]
        have := join r caps chunks b (state s.length) ⟨0⟩ (by omega) fuel 0 [] 0 (by omega) (by omega)
        simpa [sofar] using this

-- The whole call, for each way that it can go.

theorem all (r : _) (caps : List Int) (s : List (BitVec 8)) (i : Nat) (state : Nat → _) (reads : Reads Callee0.Callee0.implementation s i state)
    (short : s.length < Target.intLimit) (known : ∀ c ∈ caps, c < (Target.intLimit : Int)) (start : i ≤ s.length)
    (first : state i = r) (fuel : Nat) (enough : 2 * s.length + 2 ≤ fuel) :
    Callee0.implementation r caps fuel = .done (s.drop i) ⟨0⟩ (state s.length) := by
  have limit : 512 < Target.intLimit := by decide
  have := loop r caps s i state reads short known fuel i [] 512 256 [] [] ⟨0⟩ (by omega) start
    (by simp) (by omega) (by omega) (by simp) (by omega) (by simp) (by simp) (by simp; omega)
  unfold Callee0.implementation Callee0.entry
  rw [if_pos (by omega), if_pos (by omega)]
  rw [first] at this
  exact this

theorem nothing (r : _) (caps : List Int) (none : ∀ room, Callee0.Callee0.implementation r room = .done ([], ⟨1⟩, r))
    (fuel : Nat) (enough : 1 ≤ fuel) : Callee0.implementation r caps fuel = .done [] ⟨0⟩ r := by
  obtain ⟨more, e⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by omega⟩
  unfold Callee0.implementation Callee0.entry
  rw [if_pos (by omega), if_pos (by omega)]
  dsimp only
  rw [e, Callee0.run]
  rw [show (List.replicate (Int.toNat 0) [] : List (List (BitVec 8))) = [] from rfl]
  rw [step_last _ caps _ _ _ _ _ _ _ none]
  rfl

theorem fails (r : _) (caps : List Int) (panics : ∀ room, Callee0.Callee0.implementation r room = .panic)
    (fuel : Nat) (enough : 1 ≤ fuel) : Callee0.implementation r caps fuel = .panic := by
  obtain ⟨more, e⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by omega⟩
  unfold Callee0.implementation Callee0.entry
  rw [if_pos (by omega), if_pos (by omega)]
  dsimp only
  rw [e, Callee0.run, Callee0.step, panics]
  rfl

-- The reader

-- Read returns the next bytes, at most as many as there is room for.
theorem read_some (s : List (BitVec 8)) (j room : Nat) (q : Int) (short : s.length < Target.intLimit) (left : j < s.length) :
    Callee0.Callee0.implementation ⟨s, j, q⟩ room =
      .done ((s.drop j).take room, ⟨0⟩, ⟨s, (min (j + room) s.length : Nat), -1⟩) := by
  unfold Callee0.Callee0.implementation
  dsimp only
  rw [if_neg (by omega)]
  -- With an int of 32 bits, Go first turns the position, an int64, into an int.
  first
    | (rw [show min (max (j : Int) (-1)) (2147483648 : Int) = j by simp only [Target.intLimit] at short; omega]
       fit (j : Int))
    | skip
  simp only [Int.toNat_natCast, List.take_length, Int.toNat_zero, List.drop_zero, List.length_take, List.length_drop]
  rw [if_pos (by omega)]
  by_cases more : ((s.length - j : Nat) : Int) > room
  · rw [if_pos more, if_pos (by omega), show min room (s.length - j) = room by omega]
    fit ((j : Int) + room)
    rw [ show min (j + room) s.length = j + room by omega]
    rfl
  · rw [if_neg more]
    fit ((j : Int) + (s.length - j : Nat))
    rw [ show min (j + room) s.length = s.length by omega, List.take_of_length_le (by simp; omega)]
    simp only [show (j : Int) + (s.length - j : Nat) = s.length by omega]

theorem read_end (s : List (BitVec 8)) (j room q : Int) (none : (s.length : Int) ≤ j) :
    Callee0.Callee0.implementation ⟨s, j, q⟩ room = .done ([], ⟨1⟩, ⟨s, j, q⟩) := by
  unfold Callee0.Callee0.implementation
  exact if_pos none

theorem read_negative (s : List (BitVec 8)) (i room q : Int) (h : i < 0) :
    Callee0.Callee0.implementation ⟨s, i, q⟩ room = .panic := by
  unfold Callee0.Callee0.implementation
  dsimp only
  rw [if_neg (by omega), if_neg]
  first
    | omega
    | (rw [show min (max i (-1)) (2147483648 : Int) = -1 by omega, show (BitVec.ofInt 32 (-1)).toInt = -1 by decide]
       omega)

theorem proved : Contract := by
  intro s i p caps short known
  refine ⟨2 * s.length + 2, fun fuel enough => ?_⟩
  unfold implementation
  by_cases negative : i < 0
  · rw [if_pos negative, fails _ caps (fun room => read_negative s i room p negative) fuel (by omega)]
    rfl
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp negative)
    rw [if_neg negative]
    by_cases left : (k : Int) < s.length
    · rw [if_pos left]
      have reads : Reads Callee0.Callee0.implementation s k fun j => ⟨s, j, if k < j then -1 else p⟩ := by
        refine ⟨fun j room after inside some _ => ?_, fun room => read_end s _ room _ (by omega)⟩
        dsimp only
        rw [read_some s j room _ short inside, if_pos (show k < min (j + room) s.length by omega)]
      rw [all _ caps s k _ reads short known (by omega) (by simp) fuel enough, if_pos (show k < s.length by omega)]
      rfl
    · rw [if_neg left, nothing _ caps (fun room => read_end s k room p (by omega)) fuel (by omega)]
      rfl
