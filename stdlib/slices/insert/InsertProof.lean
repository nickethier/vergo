import Contract
open Contract

theorem fits {w : Nat} (x : Int) (wide : 2 * Target.intLimit ≤ 2 ^ w)
    (low : -(Target.intLimit : Int) ≤ x) (high : x < Target.intLimit) : (BitVec.ofInt w x).toInt = x := by
  have wide' : (2 * (Target.intLimit : Int)) ≤ ((2 ^ w : Nat) : Int) := by exact_mod_cast wide
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

-- A number that fits an int survives the round trip through a machine word.
macro "fit" x:term : tactic => `(tactic| (
  rewrite [fits $x ?_ (by omega) (by omega)]
  rotate_left
  · decide))

-- A part with natural numbers.
abbrev part (a n c : Nat) : Part := ⟨a, n, c⟩

theorem from_eq (a n c i : Nat) (inside : i ≤ n) (room : n ≤ c) (small : a + c < Target.intLimit) :
    Callee0.implementation (part a n c) i = .done (part (a + i) (n - i) (c - i)) := by
  unfold Callee0.implementation
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]
  fit ((a : Int) + i)
  fit ((n : Int) - i)
  fit ((c : Int) - i)
  simp only [part, Int.natCast_add, Int.ofNat_sub inside, Int.ofNat_sub (Nat.le_trans inside room)]

theorem to_eq (a n c j : Nat) (inside : j ≤ c) : Callee2.implementation (part a n c) j = .done (part a j c) := by
  unfold Callee2.implementation
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]

-- copy: n elements go from b to a.
def moved (mem : List (BitVec 64)) (a b n : Nat) : List (BitVec 64) :=
  mem.take a ++ (mem.drop b).take n ++ mem.drop (a + n)

theorem moved_length {mem : List (BitVec 64)} {a b n : Nat} (ha : a + n ≤ mem.length) (hb : b + n ≤ mem.length) :
    (moved mem a b n).length = mem.length := by
  simp only [moved, List.length_append, List.length_take, List.length_drop]; omega

theorem moved_get {mem : List (BitVec 64)} {a b n : Nat} (ha : a + n ≤ mem.length) (hb : b + n ≤ mem.length) (k : Nat) :
    (moved mem a b n)[k]? = if a ≤ k ∧ k < a + n then mem[b + (k - a)]? else mem[k]? := by
  simp only [moved, List.getElem?_append, List.length_append, List.length_take, List.length_drop,
    List.getElem?_take, List.getElem?_drop]
  rw [Nat.min_eq_left (by omega : a ≤ mem.length), Nat.min_eq_left (by omega : n ≤ mem.length - b)]
  by_cases h1 : k < a
  · rw [if_pos (by omega), if_pos h1, if_pos h1, if_neg (by omega)]
  · by_cases h2 : k < a + n
    · rw [if_pos h2, if_neg h1, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega), show a + n + (k - (a + n)) = k by omega]

theorem move_eq (mem : List (BitVec 64)) (a n c b m d : Nat) (small : mem.length < Target.intLimit)
    (ha : a + min n m ≤ mem.length) (hb : b + min n m ≤ mem.length) :
    Callee4.implementation mem (part a n c) (part b m d) = .done (moved mem a b (min n m)) := by
  unfold Callee4.implementation
  dsimp only
  have least : min (n : Int) m = (min n m : Nat) := by omega
  rw [least]
  generalize min n m = l at *
  fit ((b : Int) + l)
  fit ((a : Int) + l)
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [← Int.natCast_add, Int.toNat_natCast, Int.toNat_zero, List.drop_zero, List.nil_append, List.take_length, moved,
    List.drop_take, Nat.sub_zero, Nat.add_sub_cancel_left]

-- append where there is no room: a new array behind the memory.
def grown (mem : List (BitVec 64)) (a n m : Nat) : List (BitVec 64) :=
  mem ++ (mem.drop a).take n ++ List.replicate m 0

theorem grow_eq (mem : List (BitVec 64)) (a n c m : Nat) (small : mem.length + n + m < Target.intLimit)
    (ha : a + n ≤ mem.length) :
    Callee3.implementation mem (part a n c) m = .done (grown mem a n m, part mem.length (n + m) (n + m)) := by
  unfold Callee3.implementation
  dsimp only
  fit ((a : Int) + n)
  fit ((n : Int) + m)
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [← Int.natCast_add, Int.toNat_natCast, List.nil_append, grown, List.drop_take, Nat.add_sub_cancel_left, part]

theorem grown_length {mem : List (BitVec 64)} {a n m : Nat} (ha : a + n ≤ mem.length) :
    (grown mem a n m).length = mem.length + n + m := by
  simp only [grown, List.length_append, List.length_take, List.length_drop, List.length_replicate]; omega

theorem grown_old {mem : List (BitVec 64)} {a n m : Nat} (k : Nat) (old : k < mem.length) :
    (grown mem a n m)[k]? = mem[k]? := by
  rw [grown, List.append_assoc, List.getElem?_append_left old]

theorem grown_new {mem : List (BitVec 64)} {a n m : Nat} (ha : a + n ≤ mem.length) (k : Nat) (new : k < n) :
    (grown mem a n m)[mem.length + k]? = mem[a + k]? := by
  rw [grown, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by simp only [List.length_take, List.length_drop]; omega),
    show mem.length + k - mem.length = k by omega, List.getElem?_take_of_lt new, List.getElem?_drop]

-- append(s, v...)
theorem join_eq (mem : List (BitVec 64)) (a n c b m d : Nat) (small : mem.length + n + m < Target.intLimit)
    (room : n ≤ c) (ha : a + c ≤ mem.length) (hb : b + m ≤ mem.length) :
    Callee1.implementation mem (part a n c) (part b m d) =
      if n + m > c then .done (moved (grown mem a n m) (mem.length + n) b m, part mem.length (n + m) (n + m))
      else .done (moved mem (a + n) b m, part a (n + m) c) := by
  unfold Callee1.implementation
  dsimp only
  fit ((n : Int) + m)
  by_cases full : n + m > c
  · rw [if_pos (by omega), if_pos full]
    rw [show Callee1.Callee0.implementation mem (part a n c) m = _ from grow_eq mem a n c m small (by omega)]
    dsimp only [Vergo.Outcome.bind]
    have size := grown_length (m := m) (show a + n ≤ mem.length by omega)
    rw [show Callee1.Callee1.implementation _ (n : Int) = _ from from_eq mem.length (n + m) (n + m) n (by omega) (by omega) (by omega)]
    dsimp only
    rw [show Callee1.Callee2.implementation _ _ _ = _ from move_eq _ _ (n + m - n) _ _ m _ (by omega) (by omega) (by omega)]
    rw [show min (n + m - n) m = m by omega]
  · rw [if_neg (by omega), if_neg full, ← Int.natCast_add]
    rw [show Callee1.Callee3.implementation _ _ = _ from to_eq a n c (n + m) (by omega)]
    dsimp only [Vergo.Outcome.bind]
    rw [show Callee1.Callee1.implementation _ (n : Int) = _ from from_eq a (n + m) c n (by omega) (by omega) (by omega)]
    dsimp only
    rw [show Callee1.Callee2.implementation _ _ _ = _ from move_eq _ _ (n + m - n) _ _ m _ (by omega) (by omega) (by omega)]
    rw [show min (n + m - n) m = m by omega]

theorem overlaps_eq (a n c b m d : Nat) (ha : a + n < Target.intLimit) (hb : b + m < Target.intLimit) (hn : 0 < n) (hm : 0 < m) :
    Callee5.implementation (part a n c) (part b m d) = decide (a < b + m ∧ b < a + n) := by
  unfold Callee5.implementation
  dsimp only
  fit ((m : Int) - 1)
  fit ((n : Int) - 1)
  fit ((b : Int) + (m - 1))
  fit ((a : Int) + (n - 1))
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h : (a : Int) ≤ b + (m - 1)
  · rw [if_pos h]; exact decide_eq_decide.mpr (by omega)
  · rw [if_neg h]; exact (decide_eq_false (by omega)).symm

-- Reversing n elements from a on. The first i pairs have changed places.
def Mirrored (mem : List (BitVec 64)) (a n i : Nat) (now : List (BitVec 64)) : Prop :=
  now.length = mem.length ∧
  ∀ k, now[k]? = if a ≤ k ∧ k < a + n ∧ (k < a + i ∨ a + n ≤ k + i) then mem[2 * a + n - 1 - k]? else mem[k]?

theorem swap_eq (mem : List (BitVec 64)) (x y : Nat) (hx : x < mem.length) (hy : y < mem.length) :
    Callee6.Callee0.Callee1.Callee0.implementation mem x y =
      .done ((mem.set x (mem[y]?.getD 0)).set y (mem[x]?.getD 0)) := by
  unfold Callee6.Callee0.Callee1.Callee0.implementation
  simp only [List.nil_append, List.length_set, Int.toNat_natCast]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]

theorem getD_eq {xs : List (BitVec 64)} {i : Nat} (h : i < xs.length) : some (xs[i]?.getD 0) = xs[i]? := by
  simp [List.getElem?_eq_getElem h]

theorem Mirrored.next {mem now : List (BitVec 64)} {a n i : Nat} (size : a + n ≤ mem.length) (more : 2 * i + 1 < n)
    (h : Mirrored mem a n i now) :
    Mirrored mem a n (i + 1) ((now.set (a + i) (now[a + (n - 1 - i)]?.getD 0)).set (a + (n - 1 - i)) (now[a + i]?.getD 0)) := by
  obtain ⟨len, get⟩ := h
  refine ⟨by simp [len], fun k => ?_⟩
  rw [List.getElem?_set, List.getElem?_set, List.length_set]
  by_cases h1 : a + (n - 1 - i) = k
  · subst h1
    rw [if_pos rfl, if_pos (by omega), getD_eq (by omega), get, if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  rw [if_neg h1]
  by_cases h2 : a + i = k
  · subst h2
    rw [if_pos rfl, if_pos (by omega), getD_eq (by omega), get, if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  rw [if_neg h2, get]
  by_cases h3 : a ≤ k ∧ k < a + n ∧ (k < a + i ∨ a + n ≤ k + i)
  · rw [if_pos h3, if_pos (by omega)]
  · rw [if_neg h3, if_neg (by omega)]

theorem reverse_run (m0 : _) (s0 : _) (mem : List (BitVec 64)) (a n c : Nat) (small : mem.length < Target.intLimit)
    (size : a + n ≤ mem.length) :
    ∀ (fuel i : Nat) (now : List (BitVec 64)), 2 * i ≤ n + 1 → n + 1 < 2 * (i + fuel) → Mirrored mem a n i now →
      ∃ out, Callee6.Callee0.Callee1.run m0 s0 fuel now i ((n : Int) - 1 - i) (part a n c) = .done out ∧
        out.length = mem.length ∧ ∀ k, out[k]? = if a ≤ k ∧ k < a + n then mem[2 * a + n - 1 - k]? else mem[k]? := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro i now most enough inv
    rw [Callee6.Callee0.Callee1.run, Callee6.Callee0.Callee1.step]
    by_cases more : 2 * i + 1 < n
    · rw [if_pos (by omega)]
      dsimp only
      fit ((a : Int) + i)
      fit ((a : Int) + ((n : Int) - 1 - i))
      fit (1 + (i : Int))
      fit ((n : Int) - 1 - i - 1)
      have len := inv.1
      rw [show (a : Int) + i = (a + i : Nat) by omega, show (a : Int) + ((n : Int) - 1 - i) = (a + (n - 1 - i) : Nat) by omega,
        swap_eq now _ _ (by omega) (by omega)]
      dsimp only [Vergo.Outcome.bindOr]
      rw [show 1 + (i : Int) = (i + 1 : Nat) by omega, show (n : Int) - 1 - i - 1 = n - 1 - (i + 1 : Nat) by omega]
      exact ih (i + 1) _ (by omega) (by omega) (inv.next size more)
    · rw [if_neg (by omega)]
      refine ⟨now, rfl, inv.1, fun k => ?_⟩
      rw [inv.2]
      by_cases h : a ≤ k ∧ k < a + n
      · rw [if_pos h]
        by_cases h' : k < a + i ∨ a + n ≤ k + i
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega)]; congr 1; omega
      · rw [if_neg h, if_neg (by omega)]

theorem reverse_eq (mem : List (BitVec 64)) (a n c fuel : Nat) (small : mem.length < Target.intLimit)
    (size : a + n ≤ mem.length) (enough : n + 1 ≤ fuel) :
    ∃ out, Callee6.Callee0.Callee1.implementation mem (part a n c) fuel = .done out ∧
      out.length = mem.length ∧ ∀ k, out[k]? = if a ≤ k ∧ k < a + n then mem[2 * a + n - 1 - k]? else mem[k]? := by
  unfold Callee6.Callee0.Callee1.implementation Callee6.Callee0.Callee1.entry
  dsimp only
  fit ((n : Int) - 1)
  have := reverse_run mem (part a n c) mem a n c small size fuel 0 mem (by omega) (by omega)
    ⟨rfl, fun k => by rw [if_neg (by omega)]⟩
  simpa using this

-- Exchanging the first x elements of a part with the last y.
theorem rotate_eq (mem : List (BitVec 64)) (a x y c fuel : Nat) (small : mem.length < Target.intLimit)
    (room : x + y ≤ c) (size : a + c ≤ mem.length) (enough : x + y + 1 ≤ fuel) :
    ∃ out, Callee6.implementation mem (part a (x + y) c) y fuel = .done out ∧ out.length = mem.length ∧
      ∀ k, out[k]? = if a ≤ k ∧ k < a + y then mem[k + x]? else if a + y ≤ k ∧ k < a + x + y then mem[k - y]? else mem[k]? := by
  unfold Callee6.implementation Callee6.Callee0.implementation
  dsimp only
  fit (((x + y : Nat) : Int) - y)
  rw [show ((x + y : Nat) : Int) - y = x by omega]
  rw [show Callee6.Callee0.Callee0.implementation _ _ = _ from to_eq a (x + y) c x (by omega)]
  dsimp only [Vergo.Outcome.bindOr]
  obtain ⟨m1, e1, l1, g1⟩ := reverse_eq mem a x c fuel small (by omega) (by omega)
  rw [e1]
  dsimp only [Callee6.Callee0.ran1, Vergo.Run.bind]
  rw [show Callee6.Callee0.Callee2.implementation _ _ = _ from from_eq a (x + y) c x (by omega) (by omega) (by omega)]
  dsimp only
  obtain ⟨m2, e2, l2, g2⟩ := reverse_eq m1 (a + x) (x + y - x) (c - x) fuel (by omega) (by omega) (by omega)
  rw [e2]
  dsimp only
  obtain ⟨m3, e3, l3, g3⟩ := reverse_eq m2 a (x + y) c fuel (by omega) (by omega) (by omega)
  rw [e3]
  refine ⟨m3, rfl, by omega, fun k => ?_⟩
  rw [g3]
  by_cases h1 : a ≤ k ∧ k < a + y
  · rw [if_pos (by omega), if_pos h1, g2, if_pos (by omega), g1, if_neg (by omega)]
    congr 1; omega
  rw [if_neg h1]
  by_cases h2 : a + y ≤ k ∧ k < a + x + y
  · rw [if_pos (by omega), if_pos h2, g2, if_neg (by omega), g1, if_pos (by omega)]
    congr 1; omega
  rw [if_neg h2, if_neg (by omega), g2, if_neg (by omega), g1, if_neg (by omega)]

-- What the result has at each place.
theorem elements_eq (mem out : List (BitVec 64)) (a n c b m d r t i : Nat) (hi : i ≤ n) (ha : a + n ≤ mem.length)
    (hb : b + m ≤ mem.length)
    (get : ∀ k < n + m, out[r + k]? = if k < i then mem[a + k]? else if k < i + m then mem[b + (k - i)]? else mem[a + (k - m)]?) :
    elements out (part r (n + m) t) =
      (elements mem (part a n c)).take i ++ elements mem (part b m d) ++ (elements mem (part a n c)).drop i := by
  simp only [elements, Int.toNat_natCast]
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_append, List.length_append, List.length_take, List.length_drop, List.getElem?_take,
    List.getElem?_drop]
  rw [show min i (min n (mem.length - a)) = i by omega, show min m (mem.length - b) = m by omega]
  by_cases h : k < n + m
  · rw [if_pos h, get k h]
    by_cases h1 : k < i
    · rw [if_pos h1, if_pos (by omega), if_pos h1, if_pos h1, if_pos (by omega)]
    rw [if_neg h1]
    by_cases h2 : k < i + m
    · rw [if_pos h2, if_pos h2, if_neg h1, if_pos (by omega)]
    · rw [if_neg h2, if_neg h2, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

theorem proved : Contract := by
  rintro mem ⟨a, n, c⟩ ⟨b, m, d⟩ i small ⟨a0, n0, nc, ac⟩ ⟨b0, m0, md, bd⟩
  dsimp only at *
  refine ⟨(n + m + 1).toNat, fun fuel enough => ?_⟩
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le a0
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le n0
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans n0 nc)
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le b0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le m0
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans m0 md)
  unfold implementation
  dsimp only
  by_cases bad : ¬(0 ≤ i ∧ i ≤ (n : Int))
  · rw [if_neg bad, Callee0.implementation]
    by_cases neg : i < 0
    · rw [if_pos neg]; rfl
    · rw [if_neg neg, if_pos (show i > (n : Int) by omega)]; rfl
  have ok := Decidable.not_not.mp bad
  rw [if_pos ok]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le ok.1
  have hi : i ≤ n := by omega
  rw [from_eq a n c i hi (by omega) (by omega)]
  dsimp only [Vergo.Outcome.bindOr]
  by_cases empty : m = 0
  · subst empty
    rw [if_pos (show ((0 : Nat) : Int) = 0 from rfl)]
    refine ⟨mem, part a n c, rfl, by simp only [Inside]; omega, ?_, fun _ _ _ => rfl⟩
    refine elements_eq mem mem a n c b 0 d a c i hi (by omega) (by omega) (fun k hk => ?_)
    by_cases h : k < i
    · rw [if_pos h]
    · rw [if_neg h, if_neg (by omega)]; rfl
  rw [if_neg (by omega)]
  by_cases last : i = n
  · subst last
    rw [if_pos rfl, join_eq mem a i c b m d (by omega) (by omega) (by omega) (by omega)]
    by_cases full : i + m > c
    · rw [if_pos full]
      have size := grown_length (m := m) (show a + i ≤ mem.length by omega)
      have len := moved_length (mem := grown mem a i m) (a := mem.length + i) (b := b) (n := m) (by omega) (by omega)
      have get := moved_get (mem := grown mem a i m) (a := mem.length + i) (b := b) (n := m) (by omega) (by omega)
      refine ⟨_, _, rfl, by simp only [Inside]; omega, ?_, fun k hk _ => ?_⟩
      · refine elements_eq mem _ a i c b m d mem.length (i + m) i hi (by omega) (by omega) (fun k hk => ?_)
        rw [get]
        by_cases h : k < i
        · rw [if_neg (by omega), if_pos h, grown_new (by omega) k h]
        · rw [if_pos (by omega), if_neg h, if_pos hk, grown_old _ (by omega)]; congr 1; omega
      · rw [get, if_neg (by omega), grown_old k hk]
    · rw [if_neg full]
      have len := moved_length (mem := mem) (a := a + i) (b := b) (n := m) (by omega) (by omega)
      have get := moved_get (mem := mem) (a := a + i) (b := b) (n := m) (by omega) (by omega)
      refine ⟨_, _, rfl, by simp only [Inside]; omega, ?_, fun k hk out => ?_⟩
      · refine elements_eq mem _ a i c b m d a c i hi (by omega) (by omega) (fun k hk => ?_)
        rw [get]
        by_cases h : k < i
        · rw [if_neg (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg h, if_pos hk]; congr 1; omega
      · rw [get, if_neg (by omega)]
  rw [if_neg (by omega)]
  fit ((n : Int) + m)
  fit ((i : Int) + m)
  rw [show (n : Int) + m = (n + m : Nat) by omega, show (i : Int) + m = (i + m : Nat) by omega]
  by_cases full : n + m > c
  · rw [if_pos (by omega)]
    fit (((n + m : Nat) : Int) - i)
    rw [show ((n + m : Nat) : Int) - i = (n + m - i : Nat) by omega, to_eq a n c i (by omega)]
    dsimp only
    rw [grow_eq mem a i c (n + m - i) (by omega) (by omega)]
    dsimp only
    have size := grown_length (m := n + m - i) (show a + i ≤ mem.length by omega)
    rw [show i + (n + m - i) = n + m by omega]
    rw [from_eq mem.length (n + m) (n + m) i (by omega) (by omega) (by omega)]
    dsimp only
    rw [move_eq _ _ (n + m - i) _ b m d (by omega) (by omega) (by omega), show min (n + m - i) m = m by omega]
    dsimp only
    have len1 := moved_length (mem := grown mem a i (n + m - i)) (a := mem.length + i) (b := b) (n := m) (by omega) (by omega)
    have get1 := moved_get (mem := grown mem a i (n + m - i)) (a := mem.length + i) (b := b) (n := m) (by omega) (by omega)
    rw [from_eq mem.length (n + m) (n + m) (i + m) (by omega) (by omega) (by omega)]
    dsimp only
    rw [move_eq _ _ (n + m - (i + m)) _ _ (n - i) _ (by omega) (by omega) (by omega),
      show min (n + m - (i + m)) (n - i) = n - i by omega]
    generalize moved (grown mem a i (n + m - i)) (mem.length + i) b m = first at len1 get1
    have len2 := moved_length (mem := first) (a := mem.length + (i + m)) (b := a + i) (n := n - i) (by omega) (by omega)
    have get2 := moved_get (mem := first) (a := mem.length + (i + m)) (b := a + i) (n := n - i) (by omega) (by omega)
    refine ⟨_, _, rfl, by simp only [Inside]; omega, ?_, fun k hk _ => ?_⟩
    · refine elements_eq mem _ a n c b m d mem.length (n + m) i hi (by omega) (by omega) (fun k hk => ?_)
      rw [get2]
      by_cases h1 : k < i
      · rw [if_neg (by omega), if_pos h1, get1, if_neg (by omega), grown_new (by omega) k h1]
      rw [if_neg h1]
      by_cases h2 : k < i + m
      · rw [if_neg (by omega), if_pos h2, get1, if_pos (by omega), grown_old _ (by omega)]; congr 1; omega
      · rw [if_pos (by omega), if_neg h2, get1, if_neg (by omega), grown_old _ (by omega)]; congr 1; omega
    · rw [get2, if_neg (by omega), get1, if_neg (by omega), grown_old k hk]
  rw [if_neg (by omega), to_eq a n c (n + m) (by omega)]
  dsimp only
  rw [from_eq a (n + m) c (i + m) (by omega) (by omega) (by omega)]
  dsimp only
  rw [overlaps_eq b m d _ (n + m - (i + m)) _ (by omega) (by omega) (by omega) (by omega),
    from_eq a (n + m) c i (by omega) (by omega) (by omega), from_eq a (n + m) c n (by omega) (by omega) (by omega)]
  dsimp only
  by_cases over : b < a + (i + m) + (n + m - (i + m)) ∧ a + (i + m) < b + m
  · -- v goes behind s, and then changes places with the rest of s.
    rw [if_pos (decide_eq_true over)]
    rw [move_eq mem (a + n) (n + m - n) _ b m d (by omega) (by omega) (by omega), show min (n + m - n) m = m by omega]
    dsimp only
    have len1 := moved_length (mem := mem) (a := a + n) (b := b) (n := m) (by omega) (by omega)
    have get1 := moved_get (mem := mem) (a := a + n) (b := b) (n := m) (by omega) (by omega)
    generalize moved mem (a + n) b m = first at len1 get1
    obtain ⟨out, e, len, get⟩ := rotate_eq first (a + i) (n - i) m (c - i) fuel (by omega) (by omega) (by omega) (by omega)
    rw [show n + m - i = n - i + m by omega, e]
    refine ⟨out, part a (n + m) c, rfl, by simp only [Inside]; omega, ?_, fun k hk far => ?_⟩
    · refine elements_eq mem _ a n c b m d a c i hi (by omega) (by omega) (fun k hk => ?_)
      rw [get]
      by_cases h1 : k < i
      · rw [if_neg (by omega), if_neg (by omega), if_pos h1, get1, if_neg (by omega)]
      rw [if_neg h1]
      by_cases h2 : k < i + m
      · rw [if_pos (by omega), if_pos h2, get1, if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_pos (by omega), if_neg h2, get1, if_neg (by omega)]; congr 1; omega
    · rw [get, if_neg (by omega), if_neg (by omega), get1, if_neg (by omega)]
  · -- The rest of s moves up. This leaves v as it is.
    rw [if_neg (by simpa using over)]
    rw [move_eq mem _ (n + m - (i + m)) _ _ (n + m - i) _ (by omega) (by omega) (by omega),
      show min (n + m - (i + m)) (n + m - i) = n - i by omega]
    dsimp only
    have len1 := moved_length (mem := mem) (a := a + (i + m)) (b := a + i) (n := n - i) (by omega) (by omega)
    have get1 := moved_get (mem := mem) (a := a + (i + m)) (b := a + i) (n := n - i) (by omega) (by omega)
    generalize moved mem (a + (i + m)) (a + i) (n - i) = first at len1 get1
    rw [move_eq first _ (n + m - i) _ b m d (by omega) (by omega) (by omega), show min (n + m - i) m = m by omega]
    have len2 := moved_length (mem := first) (a := a + i) (b := b) (n := m) (by omega) (by omega)
    have get2 := moved_get (mem := first) (a := a + i) (b := b) (n := m) (by omega) (by omega)
    refine ⟨_, part a (n + m) c, rfl, by simp only [Inside]; omega, ?_, fun k hk far => ?_⟩
    · refine elements_eq mem _ a n c b m d a c i hi (by omega) (by omega) (fun k hk => ?_)
      rw [get2]
      by_cases h1 : k < i
      · rw [if_neg (by omega), if_pos h1, get1, if_neg (by omega)]
      rw [if_neg h1]
      by_cases h2 : k < i + m
      · rw [if_pos (by omega), if_pos h2, get1, if_neg (by omega)]; congr 1; omega
      · rw [if_neg (by omega), if_neg h2, get1, if_pos (by omega)]; congr 1; omega
    · rw [get2, if_neg (by omega), get1, if_neg (by omega)]
