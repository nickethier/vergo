import Contract
open Contract SHA256

-- How it fits together: Block is one call of blockGeneric, write is Write, checked is
-- checkSum, summed is Sum, and pieces_loop is the loop of Sums.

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

-- The same with a fact h about every width that is large enough.
macro "sized" h:term : tactic => `(tactic| (
  rewrite [($h) _ ?_]
  rotate_left
  · decide))

theorem big : 2 ^ 20 < Target.intLimit := by decide

namespace Block

-- RotateLeft32 by a negative number turns to the right.
theorem rotates (x : Word) :
    _root_.Callee1.Callee0.Callee0.implementation x (-2) = x.rotateRight 2 ∧
      _root_.Callee1.Callee0.Callee0.implementation x (-13) = x.rotateRight 13 ∧
    _root_.Callee1.Callee0.Callee0.implementation x (-22) = x.rotateRight 22 ∧
      _root_.Callee1.Callee0.Callee0.implementation x (-6) = x.rotateRight 6 ∧
    _root_.Callee1.Callee0.Callee0.implementation x (-11) = x.rotateRight 11 ∧
      _root_.Callee1.Callee0.Callee0.implementation x (-25) = x.rotateRight 25 ∧
    _root_.Callee1.Callee0.Callee0.implementation x (-7) = x.rotateRight 7 ∧
      _root_.Callee1.Callee0.Callee0.implementation x (-18) = x.rotateRight 18 ∧
    _root_.Callee1.Callee0.Callee0.implementation x (-17) = x.rotateRight 17 ∧
      _root_.Callee1.Callee0.Callee0.implementation x (-19) = x.rotateRight 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact BitVec.or_comm _ _

theorem table : ∀ t, t < 64 → Callee1.Callee0.table0 (t : Nat) = K.getD t 0 := by decide

-- The first byte of a word is the highest one.
theorem joined (a b c d : Byte) :
    ((((if (24 : Nat) < 32 then BitVec.ofNat 32 a.toNat <<< (24 : Nat) else 0) |||
      (if (16 : Nat) < 32 then BitVec.ofNat 32 b.toNat <<< (16 : Nat) else 0)) |||
      (if (8 : Nat) < 32 then BitVec.ofNat 32 c.toNat <<< (8 : Nat) else 0)) ||| BitVec.ofNat 32 d.toNat) = a ++ b ++ c ++ d := by
  simp only [BitVec.ofNat_toNat, show (24 : Nat) < 32 by decide, show (16 : Nat) < 32 by decide, show (8 : Nat) < 32 by decide, if_true]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega]
  by_cases h2 : i < 16
  · simp [h1, h2, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega, BitVec.getLsbD_of_ge d i (by omega)]
  by_cases h3 : i < 24
  · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega, show i - 16 < 32 by omega, show i - 8 - 8 = i - 16 by omega,
      BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i - 8) (by omega)]
  · simp [h1, h2, h3, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 24 < 32 by omega,
      show i - 8 - 8 - 8 = i - 24 by omega, BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i - 8) (by omega),
      BitVec.getLsbD_of_ge b (i - 16) (by omega)]

theorem getD_take (q : List Byte) {i n : Nat} (h : i < n) : (q.take n).getD i 0 = (q[i]?).getD 0 := by
  simp [h]

-- One of the 64 rounds. The round after the last one adds the old hash value.
theorem step_round (dig d : _) (p q : List Byte) (H s : State) (w : Vector Word 64) (t : Nat) (inside : t < 64)
    (full : 64 ≤ q.length) (before : ∀ i, i < t → (w[i]?).getD 0 = W (q.take 64) i) :
    Callee1.Callee0.step dig p true q H.a H.b H.c H.d H.e H.f H.g H.h s.a s.b s.c s.d s.e s.f s.g s.h t w d =
      let n := round (q.take 64) s t
      let w := w.setIfInBounds t (W (q.take 64) t)
      if t + 1 < 64 then .next true q H.a H.b H.c H.d H.e H.f H.g H.h n.a n.b n.c n.d n.e n.f n.g n.h (t + 1 : Nat) w d
      else .next false (q.drop 64) (H.a + n.a) (H.b + n.b) (H.c + n.c) (H.d + n.d) (H.e + n.e) (H.f + n.f) (H.g + n.g) (H.h + n.h)
        0 0 0 0 0 0 0 0 0 w d := by
  have big := big
  have ti : (0 ≤ (t : Int) ∧ (t : Int) < 64) := by omega
  have again (v : Word) : ((w.setIfInBounds t v)[t]?).getD 0 = v := by
    rw [Vector.getElem?_setIfInBounds_self]; simp [inside]
  have e1 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (1 + (t : Int))).toInt = (t + 1 : Nat) :=
    by rw [fits _ wide (by omega) (by omega)]; omega
  have count : (0 ≤ (t : Int) ∧ (t : Int) < (List.replicate 64 (0 : BitVec 8)).length) := by simp; omega
  change (0 ≤ (t : Int) ∧ (t : Int) < ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).length) at count
  have turned := rotates
  simp only [forall_and] at turned
  have last : (((t + 1 : Nat) : Int) < 64) = (t + 1 < 64) := by apply propext; omega
  unfold Callee1.Callee0.step
  rw [if_pos rfl]
  by_cases early : t < 16
  · have j0 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((t : Int) * 4)).toInt = (4 * t : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j1 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (1 + ((4 * t : Nat) : Int))).toInt = (4 * t + 1 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j2 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (2 + ((4 * t : Nat) : Int))).toInt = (4 * t + 2 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j3 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (3 + ((4 * t : Nat) : Int))).toInt = (4 * t + 3 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have c0 : (0 ≤ ((4 * t : Nat) : Int) ∧ ((4 * t : Nat) : Int) < q.length) := by omega
    have c1 : (0 ≤ ((4 * t + 1 : Nat) : Int) ∧ ((4 * t + 1 : Nat) : Int) < q.length) := by omega
    have c2 : (0 ≤ ((4 * t + 2 : Nat) : Int) ∧ ((4 * t + 2 : Nat) : Int) < q.length) := by omega
    have c3 : (0 ≤ ((4 * t + 3 : Nat) : Int) ∧ ((4 * t + 3 : Nat) : Int) < q.length) := by omega
    have value : W (q.take 64) t = (q[4 * t]?).getD 0 ++ (q[4 * t + 1]?).getD 0 ++ (q[4 * t + 2]?).getD 0 ++ (q[4 * t + 3]?).getD 0 := by
      rw [W, if_pos early, word, getD_take q (by omega), getD_take q (by omega), getD_take q (by omega), getD_take q (by omega)]
    rw [if_pos (show (t : Int) < 16 by omega)]
    sized j0
    sized j1
    sized j2
    sized j3
    sized e1
    simp only [if_pos c0, if_pos c1, if_pos c2, if_pos c3, if_pos ti, Int.toNat_natCast, joined, ← value, again, turned, table t inside,
      last, if_pos count]
    split <;> simp [round, bigSigma0, bigSigma1, ch, maj, List.take_length] <;> omega
  · have j2 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((t : Int) - 2)).toInt = (t - 2 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j15 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((t : Int) - 15)).toInt = (t - 15 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j7 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((t : Int) - 7)).toInt = (t - 7 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have j16 (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((t : Int) - 16)).toInt = (t - 16 : Nat) :=
      by rw [fits _ wide (by omega) (by omega)]; omega
    have within (k : Nat) : (0 ≤ ((t - k : Nat) : Int) ∧ ((t - k : Nat) : Int) < 64) := by omega
    have value : W (q.take 64) t = smallSigma1 (W (q.take 64) (t - 2)) + W (q.take 64) (t - 7) + smallSigma0 (W (q.take 64)
      (t - 15)) + W (q.take 64) (t - 16) := by
      rw [W, if_neg early]
    rw [if_neg (show ¬(t : Int) < 16 by omega)]
    sized j2
    sized j15
    sized j7
    sized j16
    sized e1
    simp only [smallSigma0, smallSigma1] at value
    simp only [if_pos (within _), if_pos ti, Int.toNat_natCast, before (t - 2) (by omega), before (t - 7) (by omega),
      before (t - 15) (by omega),
      before (t - 16) (by omega), turned, ← value, again, table t inside, last, if_pos count]
    split <;> simp [round, bigSigma0, bigSigma1, ch, maj, List.take_length] <;> omega
end Block

def vec (s : State) : Vector Word 8 := #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

namespace Block

-- The start of a block, and the end of the text.
theorem step_start (dig d : _) (p q : List Byte) (H s : State) (w : Vector Word 64) (t : Int) (full : 64 ≤ q.length) :
    Callee1.Callee0.step dig p false q H.a H.b H.c H.d H.e H.f H.g H.h s.a s.b s.c s.d s.e s.f s.g s.h t w d =
      .next true q H.a H.b H.c H.d H.e H.f H.g H.h H.a H.b H.c H.d H.e H.f H.g H.h 0 w d := by
  unfold Callee1.Callee0.step
  rw [if_neg (by decide), if_pos (by omega), if_pos (by decide)]

theorem replaced (v : Vector Word 8) (s : State) :
    ((((((((v.setIfInBounds (Int.toNat 0) s.a).setIfInBounds (Int.toNat 1) s.b).setIfInBounds (Int.toNat 2) s.c).setIfInBounds
      (Int.toNat 3) s.d).setIfInBounds (Int.toNat 4) s.e).setIfInBounds (Int.toNat 5) s.f).setIfInBounds (Int.toNat 6) s.g).setIfInBounds
      (Int.toNat 7) s.h) = vec s := by
  obtain ⟨⟨l⟩, size⟩ := v
  match l, size with
  | [_, _, _, _, _, _, _, _], _ => simp [vec, Vector.setIfInBounds]

theorem step_end (dig d : _) (p q : List Byte) (H s : State) (w : Vector Word 64) (t : Int) (few : q.length < 64) :
    Callee1.Callee0.step dig p false q H.a H.b H.c H.d H.e H.f H.g H.h s.a s.b s.c s.d s.e s.f s.g s.h t w d =
      .done { d with f_h := vec H } := by
  unfold Callee1.Callee0.step
  rw [if_neg (by decide), if_neg (by omega), replaced]
  rfl

theorem run_round (dig d : _) (p q : List Byte) (H : State) (full : 64 ≤ q.length) (fuel : Nat) :
    ∀ (n t : Nat) (w : Vector Word 64), t + n = 64 → 0 < n → (∀ i, i < t → (w[i]?).getD 0 = W (q.take 64) i) →
      let s := (List.range t).foldl (round (q.take 64)) H
      ∃ w', Callee1.Callee0.run dig p (fuel + n) true q H.a H.b H.c H.d H.e H.f H.g H.h s.a s.b s.c s.d s.e s.f s.g s.h t w d =
        let c := compress H (q.take 64)
        Callee1.Callee0.run dig p fuel false (q.drop 64) c.a c.b c.c c.d c.e c.f c.g c.h 0 0 0 0 0 0 0 0 0 w' d := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro t w total _ before s
    rw [← Nat.add_assoc, Callee1.Callee0.run, step_round dig d p q H s w t (by omega) full before]
    dsimp only
    have next : round (q.take 64) s t = (List.range (t + 1)).foldl (round (q.take 64)) H := by
      rw [List.range_succ, List.foldl_append]; rfl
    rw [next]
    by_cases more : t + 1 < 64
    · rw [if_pos more]
      have positive : 0 < n := by omega
      refine ih (t + 1) _ (by omega) positive fun i below => ?_
      rw [Vector.getElem?_setIfInBounds]
      by_cases same : t = i
      · subst same; simp [show t < 64 by omega]
      · rw [if_neg same]; exact before i (by omega)
    · rw [if_neg more]
      have all : t + 1 = 64 := by omega
      have none : n = 0 := by omega
      subst none
      refine ⟨w.setIfInBounds t (W (q.take 64) t), ?_⟩
      rw [all]
      simp only [compress, BitVec.add_comm]
      rfl

theorem run_blocks (dig d : _) (p : List Byte) :
    ∀ (n : Nat) (q : List Byte) (H s : State) (w : Vector Word 64) (t : Int) (fuel : Nat), q.length = 64 * n →
      65 * n + 1 ≤ fuel →
      Callee1.Callee0.run dig p fuel false q H.a H.b H.c H.d H.e H.f H.g H.h s.a s.b s.c s.d s.e s.f s.g s.h t w d =
        .done { d with f_h := vec (hashBlocks n H q) } := by
  intro n
  induction n with
  | zero =>
    intro q H s w t fuel size enough
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Callee1.Callee0.run, step_end dig d p q H s w t (by omega)]
    rfl
  | succ n ih =>
    intro q H s w t fuel size enough
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 64 + 1 := ⟨fuel - 65, by omega⟩
    rw [Callee1.Callee0.run, step_start dig d p q H s w t (by omega)]
    obtain ⟨w', e⟩ := run_round dig d p q H (by omega) fuel 64 0 w rfl (by decide) (by intros; omega)
    refine e.trans ?_
    exact ih (q.drop 64) _ ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ w' 0 fuel (by simp; omega) (by omega)

theorem hashes (d : _) (p : List Byte) (n : Nat) (H : State) (fuel : Nat) (size : p.length = 64 * n)
    (enough : 65 * n + 1 ≤ fuel) (now : d.f_h = vec H) :
    Callee1.Callee0.implementation d p fuel = .done { d with f_h := vec (hashBlocks n H p) } := by
  unfold Callee1.Callee0.implementation
  have start : Callee1.Callee0.entry d p = .next false p H.a H.b H.c H.d H.e H.f H.g H.h 0 0 0 0 0 0 0 0 0 (Vector.replicate 64 0) d := by
    unfold Callee1.Callee0.entry; rw [now]; rfl
  rw [start]
  exact run_blocks d d p n p H ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ _ 0 fuel size enough
end Block

-- The model has blockGeneric twice: once for the calls of Write from Sums, and once for the call of Write from checkSum.
def same : Callee2.Callee0.Callee1.Callee0.Step → Callee1.Callee0.Step
  | .next a b c d e f g h i j k l m n o p q r s t u => .next a b c d e f g h i j k l m n o p q r s t u
  | .done r => .done r
  | .invalid => .invalid
  | .panic => .panic
  | .exhausted => .exhausted

theorem same_step (dig p s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20) :
    same (Callee2.Callee0.Callee1.Callee0.step dig p s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20) =
      Callee1.Callee0.step dig p s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 := by
  unfold Callee2.Callee0.Callee1.Callee0.step Callee1.Callee0.step
  have rotate : Callee2.Callee0.Callee1.Callee0.Callee0.implementation = Callee1.Callee0.Callee0.implementation := rfl
  have table : Callee2.Callee0.Callee1.Callee0.table0 = Callee1.Callee0.table0 := rfl
  simp only [apply_ite same, rotate, table]
  simp only [same]

theorem same_run (dig p) : ∀ (fuel : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20),
    same (Callee2.Callee0.Callee1.Callee0.run dig p fuel s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20) =
      Callee1.Callee0.run dig p fuel s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intros
    rw [Callee2.Callee0.Callee1.Callee0.run, Callee1.Callee0.run, ← same_step]
    generalize Callee2.Callee0.Callee1.Callee0.step dig p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = r
    cases r <;> first | exact ih .. | rfl

theorem same_block (dig p fuel) :
    same (Callee2.Callee0.Callee1.Callee0.implementation dig p fuel) = Callee1.Callee0.implementation dig p fuel := by
  unfold Callee2.Callee0.Callee1.Callee0.implementation Callee1.Callee0.implementation
  have start : same (Callee2.Callee0.Callee1.Callee0.entry dig p) = Callee1.Callee0.entry dig p := by
    unfold Callee2.Callee0.Callee1.Callee0.entry Callee1.Callee0.entry
    simp only [apply_ite same]
    simp only [same]
  rw [← start]
  generalize Callee2.Callee0.Callee1.Callee0.entry dig p = r
  cases r <;> first | exact same_run .. | rfl

theorem same_ran (r) : Callee2.Callee0.Callee1.ran0 r = Callee1.ran0 (same r) := by cases r <;> rfl

-- The same for Write.
def sameWrite : Callee2.Callee0.Callee1.Step → Callee1.Step
  | .next a b c d => .next a b c d
  | .done a b c => .done a b c
  | .invalid => .invalid
  | .panic => .panic
  | .exhausted => .exhausted

theorem same_bind (r : Vergo.Run α) (f : α → Callee2.Callee0.Callee1.Step) :
    sameWrite (r.bind f .panic .exhausted) = r.bind (fun x => sameWrite (f x)) .panic .exhausted := by cases r <;> rfl

theorem sameWrite_step (d p b s0 s1 s2 s3) :
    sameWrite (Callee2.Callee0.Callee1.step d p b s0 s1 s2 s3) = Callee1.step d p b s0 s1 s2 s3 := by
  unfold Callee2.Callee0.Callee1.step Callee1.step
  simp only [apply_ite sameWrite, same_bind, same_ran, same_block]
  simp only [sameWrite]

theorem sameWrite_entry (d p b) : sameWrite (Callee2.Callee0.Callee1.entry d p b) = Callee1.entry d p b := by
  unfold Callee2.Callee0.Callee1.entry Callee1.entry
  simp only [apply_ite sameWrite, same_bind, same_ran, same_block]
  simp only [sameWrite]

theorem sameWrite_run (d p b) : ∀ (fuel : Nat) (s0 s1 s2 s3),
    sameWrite (Callee2.Callee0.Callee1.run d p b fuel s0 s1 s2 s3) = Callee1.run d p b fuel s0 s1 s2 s3 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intros
    rw [Callee2.Callee0.Callee1.run, Callee1.run, ← sameWrite_step]
    generalize Callee2.Callee0.Callee1.step d p b _ _ _ _ = r
    cases r <;> first | exact ih .. | rfl

theorem same_write (d p fuel) :
    sameWrite (Callee2.Callee0.Callee1.implementation d p fuel) = Callee1.implementation d p fuel := by
  unfold Callee2.Callee0.Callee1.implementation Callee1.implementation
  rw [← sameWrite_entry]
  generalize Callee2.Callee0.Callee1.entry d p fuel = r
  cases r <;> first | exact sameWrite_run .. | rfl

-- The hash value after two texts, if the first one ends with a full block.
theorem hashBlocks_append : ∀ (a b : Nat) (h : State) (x y : List Byte), x.length = 64 * a →
    hashBlocks (a + b) h (x ++ y) = hashBlocks b (hashBlocks a h x) y := by
  intro a
  induction a with
  | zero => intro b h x y e; rw [List.eq_nil_of_length_eq_zero (l := x) (by omega), Nat.zero_add]; rfl
  | succ a ih =>
    intro b h x y e
    rw [show a + 1 + b = a + b + 1 by omega, hashBlocks, hashBlocks, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
    exact ih b _ _ _ (by simp; omega)

theorem hashBlocks_first : ∀ (n : Nat) (h : State) (x : List Byte), 64 * n ≤ x.length →
    hashBlocks n h (x.take (64 * n)) = hashBlocks n h x := by
  intro n h x le
  have := hashBlocks_append n 0 h (x.take (64 * n)) (x.drop (64 * n)) (by simp; omega)
  rw [List.take_append_drop] at this
  exact this.symm

-- What a Digest knows after the bytes text: the hash value of the full blocks, and the bytes that are left. The field len
-- is stated apart, because Write adds to it first.
def Knows (d : GoRecords.«Digest») (text : List Byte) (length : BitVec 64) : Prop :=
  d.f_is224 = false ∧ d.f_len = length ∧
  ∃ (n : Nat) (full rest : List Byte), text = full ++ rest ∧ full.length = 64 * n ∧ rest.length < 64 ∧
    d.f_h = vec (hashBlocks n initial full) ∧ d.f_nx = rest.length ∧ d.f_x.take rest.length = rest

-- n &^ 63 is n without what is left after the full blocks.
theorem lowest (w n : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) (short : n < Target.intLimit) :
    (BitVec.ofInt w (n : Int) &&& ~~~(BitVec.ofInt w 63)).toInt = (64 * (n / 64) : Nat) := by
  have e : BitVec.ofInt w (n : Int) &&& ~~~(BitVec.ofInt w 63) = BitVec.ofInt w ((64 * (n / 64) : Nat) : Int) := by
    rw [show (63 : Int) = ((63 : Nat) : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have split : 64 * (n / 64) = 2 ^ 6 * (n / 2 ^ 6) := rfl
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, split,
      Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
    rw [show 63 = 2 ^ 6 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases low : i < 6
    · simp [low]; omega
    · simp [low, show 6 ≤ i by omega, show i - 6 + 6 = i by omega]
  rw [e]
  exact fits _ wide (by omega) (by omega)

theorem ran (r : Callee1.Callee0.Step) (d : GoRecords.«Digest») (h : r = .done d) : Callee1.ran0 r = .done d := by rw [h]; rfl

-- Enough steps for a text of n bytes.
def cost (n : Nat) : Nat := 65 * n + 70000

-- The loop over parts of 64 KiB, and what follows it.
theorem write_loop (dig) (p : List Byte) (budget : Nat) (total : Int) (length : BitVec 64) :
    ∀ (fuel : Nat) (q : List Byte) (d : GoRecords.«Digest») (n : Nat) (full : List Byte), q.length < Target.intLimit →
      cost q.length ≤ budget → q.length + 1 ≤ fuel → full.length = 64 * n →
      d.f_is224 = false → d.f_len = length → d.f_h = vec (hashBlocks n initial full) → d.f_nx = 0 →
      ∃ d', Callee1.run dig p budget fuel q (64 * (q.length / 64) : Nat) total d = .done d' total false ∧ Knows d' (full ++ q) length := by
  have big := big
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro q d n full short rich enough size kind len now none
    unfold cost at rich
    rw [Callee1.run, Callee1.step]
    by_cases more : 65536 < 64 * (q.length / 64)
    · rw [if_pos (by omega), if_pos (by omega)]
      have cut : (q.take 65536).length = 64 * 1024 := by simp; omega
      rw [show Int.toNat 65536 = 65536 from rfl, show Int.toNat 0 = 0 from rfl, List.drop_zero,
        ran _ _ (Block.hashes d (q.take 65536) 1024 _ budget cut (by omega) now)]
      dsimp only [Vergo.Run.bind]
      rw [if_pos (by omega), Int.toNat_natCast, List.take_length]
      have e (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) :
          (BitVec.ofInt w (((64 * (q.length / 64) : Nat) : Int) - 65536)).toInt = (64 * ((q.drop 65536).length / 64) : Nat) := by
        rw [fits _ wide (by omega) (by omega), List.length_drop]; omega
      sized e
      dsimp only
      obtain ⟨d', run, knows⟩ := ih (q.drop 65536)
        { d with f_h := vec (hashBlocks 1024 (hashBlocks n initial full) (q.take 65536)) } (n + 1024) (full ++ q.take 65536)
        (by simp; omega) (by simp [cost]; omega) (by simp; omega) (by simp; omega) kind len
        (by rw [hashBlocks_append _ _ _ _ _ size]) none
      refine ⟨d', run, ?_⟩
      rwa [List.append_assoc, List.take_append_drop] at knows
    · rw [if_neg (by omega), if_pos (by omega)]
      generalize same : q.length / 64 = k at *
      have cut : (q.take (64 * k)).length = 64 * k := by simp; omega
      rw [show Int.toNat 0 = 0 from rfl, List.drop_zero, Int.toNat_natCast,
        ran _ _ (Block.hashes d (q.take (64 * k)) k _ budget cut (by omega) now)]
      dsimp only [Vergo.Run.bind]
      rw [if_pos (by omega), Int.toNat_natCast, List.take_length]
      have split : full ++ q = (full ++ q.take (64 * k)) ++ q.drop (64 * k) := by rw [List.append_assoc, List.take_append_drop]
      have left : (q.drop (64 * k)).length < 64 := by simp; omega
      have joined : (full ++ q.take (64 * k)).length = 64 * (n + k) := by simp; omega
      by_cases some : ((q.drop (64 * k)).length : Int) > 0
      · rw [if_pos some, if_pos (by omega)]
        refine ⟨_, rfl, kind, len, n + k, _, _, split, joined, left, ?_, by dsimp only; omega, ?_⟩
        · dsimp only; rw [hashBlocks_append _ _ _ _ _ size]
        · dsimp only; rw [List.drop_zero, List.take_of_length_le (i := Int.toNat _) (by omega), List.take_length]
      · rw [if_neg some]
        have nil : q.drop (64 * k) = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨_, rfl, kind, len, n + k, _, _, split, joined, left, ?_, by rw [nil]; exact none, by rw [nil]; rfl⟩
        dsimp only; rw [hashBlocks_append _ _ _ _ _ size]

-- What Write does with the bytes q after it has filled the block that it had begun.
theorem finish (dig d : GoRecords.«Digest») (p q full : List Byte) (n fuel : Nat) (total : Int) (length : BitVec 64)
    (short : q.length < Target.intLimit) (enough : cost q.length ≤ fuel) (size : full.length = 64 * n)
    (kind : d.f_is224 = false) (len : d.f_len = length) (now : d.f_h = vec (hashBlocks n initial full)) (none : d.f_nx = 0) :
    ∃ d', (match (if (q.length : Int) ≥ 64 then Callee1.Step.next q (64 * (q.length / 64) : Nat) total d
        else if (q.length : Int) > 0 then
          (if 0 ≤ (0 : Nat) ∧ 0 ≤ min 64 (q.length : Int) ∧ min 64 (q.length : Int) ≤ q.length then
            Callee1.Step.done ⟨d.f_h, q.take (min 64 (q.length : Int)).toNat, min 64 (q.length : Int), d.f_len, d.f_is224⟩ total false
          else .panic)
        else Callee1.Step.done d total false) with
      | .next a b c d => Callee1.run dig p fuel fuel a b c d
      | other => other) = Callee1.Step.done d' total false ∧ Knows d' (full ++ q) length := by
  by_cases blocks : (q.length : Int) ≥ 64
  · rw [if_pos blocks]
    exact write_loop dig p fuel total length fuel q d n full short enough (by unfold cost at enough; omega) size kind len now none
  · rw [if_neg blocks]
    by_cases some : (q.length : Int) > 0
    · rw [if_pos some, if_pos (by omega)]
      refine ⟨_, rfl, kind, len, n, full, q, rfl, size, by omega, now, by dsimp only; omega, ?_⟩
      dsimp only
      rw [List.take_of_length_le (i := Int.toNat _) (by omega), List.take_length]
    · rw [if_neg some]
      have nil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst nil
      exact ⟨_, rfl, kind, len, n, full, [], rfl, size, by decide, now, none, rfl⟩

theorem write (d : GoRecords.«Digest») (m p : List Byte) (length : BitVec 64) (fuel : Nat) (short : p.length < Target.intLimit)
    (enough : cost p.length ≤ fuel) (knows : Knows d m length) :
    ∃ d', Callee1.implementation d p fuel = .done d' p.length false ∧ Knows d' (m ++ p) (length + BitVec.ofNat 64 p.length) := by
  have big := big
  obtain ⟨kind, len, n, full, rest, rfl, size, few, now, nx, x⟩ := knows
  have len' : d.f_len + BitVec.ofInt 64 (p.length : Int) = length + BitVec.ofNat 64 p.length := by rw [len, BitVec.ofInt_natCast]
  unfold Callee1.implementation Callee1.entry
  rw [nx, len']
  generalize length + BitVec.ofNat 64 p.length = length'
  simp only [Int.toNat_natCast, x, List.take_length, show Int.toNat 0 = 0 from rfl, List.drop_zero]
  by_cases begun : rest = []
  · subst begun
    rw [if_neg (by simp)]
    sized (fun w wide => lowest w p.length wide short)
    exact finish d ⟨d.f_h, d.f_x, ((List.length ([] : List Byte)) : Nat), length',
      d.f_is224⟩ p p (full ++ []) n fuel p.length length' short enough (by simpa using size) kind rfl (by simpa using now) rfl
  · have some : 0 < rest.length := List.length_pos_iff.mpr begun
    have all : rest.length ≤ d.f_x.length := by have := congrArg List.length x; simp at this; omega
    have room (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (64 - (rest.length : Int))).toInt =
      (64 - rest.length : Nat) := by
      rw [fits _ wide (by omega) (by omega)]; omega
    rw [if_pos (by omega), if_pos (by omega)]
    sized room
    obtain ⟨c, is⟩ : ∃ c, c = min (64 - rest.length) p.length := ⟨_, rfl⟩
    rw [show min ((64 - rest.length : Nat) : Int) (p.length : Int) = (c : Nat) by omega]
    have sum (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w ((rest.length : Int) + (c : Nat))).toInt =
      (rest.length + c : Nat) := by
      rw [fits _ wide (by omega) (by omega)]; omega
    sized sum
    simp only [Int.toNat_natCast]
    rw [if_pos (by omega)]
    have split : full ++ rest ++ p = full ++ (rest ++ p.take c) ++ p.drop c := by simp
    rw [split]
    have less : (p.drop c).length = p.length - c := List.length_drop
    sized (fun w wide => lowest w (p.drop c).length wide (by omega))
    by_cases filled : rest.length + c = 64
    · rw [if_pos (by omega)]
      have block : (rest ++ p.take c).length = 64 * 1 := by simp; omega
      rw [ran _ _ (Block.hashes ⟨d.f_h, rest ++ p.take c, (rest.length + c : Nat), length',
        d.f_is224⟩ (rest ++ p.take c) 1 _ fuel block (by unfold cost at enough; omega) now)]
      dsimp only [Vergo.Run.bind]
      rw [if_pos (by omega)]
      exact finish d ⟨vec (hashBlocks 1 (hashBlocks n initial full) (rest ++ p.take c)), rest ++ p.take c, 0, length',
        d.f_is224⟩ p (p.drop c) (full ++ (rest ++ p.take c)) (n + 1) fuel p.length
        length' (by omega) (by unfold cost at *; omega) (by rw [List.length_append]; omega) kind rfl
          (by rw [hashBlocks_append _ _ _ _ _ size]) rfl
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      have nil : p.drop c = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨_, rfl, kind, rfl, n, full, rest ++ p.take c, by rw [nil, List.append_nil], size, by simp; omega, now, by simp; omega, ?_⟩
      exact List.take_length

theorem same_write_ran (d p fuel d' n e) (h : Callee1.implementation d p fuel = .done d' n e) :
    Callee2.Callee0.ran1 (Callee2.Callee0.Callee1.implementation d p fuel) = .done (d', n, e) := by
  rw [← same_write] at h
  revert h
  generalize Callee2.Callee0.Callee1.implementation d p fuel = r
  cases r <;> simp [sameWrite, Callee2.Callee0.ran1]

theorem length_pad (m : List Byte) : (pad m).length % 64 = 0 := by
  simp [pad, lengthBytes]; omega

-- The rest of a message after t zeros and ones, as checkSum makes it.
theorem ending (m : List Byte) (t : Nat) (is : t = (119 - m.length % 64) % 64 + 1) :
    m ++ (((List.replicate (Int.toNat 72) 0 : List Byte).set (Int.toNat 0) 128).take t ++
      lengthBytes (BitVec.ofNat 64 (8 * m.length))) = pad m := by
  have le : t ≤ 64 := by omega
  rw [pad, is, List.append_assoc, List.append_assoc, show Int.toNat 72 = 71 + 1 from rfl, List.replicate_succ]
  simp only [Int.toNat, List.set_cons_zero, List.take_succ_cons, List.take_replicate, List.cons_append]
  rw [Nat.min_eq_left (by omega)]
  rfl

theorem eightfold (n : Nat) : (if (3 : Nat) < 64 then BitVec.ofNat 64 n <<< (3 : Nat) else 0) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq]
  omega

-- The place t for the length, on a processor with 64 bits and on one with 32. The
-- latter first makes sure that the number fits.
theorem place (k r : Nat) (c x : BitVec 64) (this : c.toNat = k) (is : x.toNat = r) (le : r ≤ k) (small : k ≤ 120) :
    (BitVec.ofNat 64 (c - x).toNat).toInt = (k - r : Nat) ∧
    (BitVec.ofNat 32 (if c - x ≤ 2147483648 then c - x else 2147483648).toNat).toInt = (k - r : Nat) := by
  have e : (c - x).toNat = k - r := by rw [BitVec.toNat_sub, is, this]; omega
  have fine : c - x ≤ 2147483648 := by rw [BitVec.le_def, e]; simp; omega
  rw [if_pos fine, e]
  constructor <;> rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega

theorem checked (d : GoRecords.«Digest») (m : List Byte) (fuel : Nat) (enough : cost 72 ≤ fuel)
    (knows : Knows d m (BitVec.ofNat 64 m.length)) :
    ∃ d', Callee2.Callee0.implementation d fuel = .done d' (sha256 m) ∧ d'.f_is224 = false := by
  have big := big
  have ⟨kind, len, _⟩ := knows
  have rem : (BitVec.ofNat 64 m.length % 64).toNat = m.length % 64 := by simp
  have written (t : Nat) (is : t = (119 - m.length % 64) % 64 + 1) :
      ∃ d', Callee2.Callee0.ran1 (Callee2.Callee0.Callee1.implementation d (((List.replicate (Int.toNat 72) 0 : List Byte).set
        (Int.toNat 0) 128).take t ++
          lengthBytes (BitVec.ofNat 64 (8 * m.length))) fuel) = .done d' ∧ d'.1.f_is224 = false ∧ d'.1.f_nx = 0 ∧
        d'.1.f_h = vec (hashBlocks ((pad m).length / 64) initial (pad m)) := by
    have size : (((List.replicate (Int.toNat 72) 0 : List Byte).set (Int.toNat 0) 128).take t ++
          lengthBytes (BitVec.ofNat 64 (8 * m.length))).length ≤ 72 := by simp [lengthBytes]; omega
    obtain ⟨d', e, kind, -, n, full, rest, text, whole, few, now, nx,
      -⟩ := write d m _ _ fuel (Nat.lt_of_le_of_lt size (by omega)) (by unfold cost at *; omega) knows
    rw [ending m t is] at text
    have := length_pad m
    have := congrArg List.length text
    rw [List.length_append] at this
    have none : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst none
    rw [List.append_nil] at text
    refine ⟨_, same_write_ran _ _ _ _ _ _ e, kind, nx, ?_⟩
    rw [text, whole, Nat.mul_div_cancel_left _ (by decide)]
    exact now
  have padded (x : List Byte) (v : BitVec 64) :
      Callee2.Callee0.Callee0.implementation ⟨⟩ (x.drop (Int.toNat 0)) v = x ++ lengthBytes v := by
    simp [Callee2.Callee0.Callee0.implementation, lengthBytes, -BitVec.toNat_ushiftRight]
  unfold Callee2.Callee0.implementation
  rw [len, if_pos (by decide), if_pos (by decide), if_pos (by decide)]
  have small : (BitVec.ofNat 64 m.length % 64 < 56) = (m.length % 64 < 56) := by rw [BitVec.lt_def, rem]; rfl
  simp only [small, eightfold]
  by_cases first : m.length % 64 < 56
  · rw [if_pos first]
    obtain ⟨d', e, kind, nx, now⟩ := written (56 - m.length % 64) (by omega)
    have ⟨wide, narrow⟩ := place 56 (m.length % 64) 56 (BitVec.ofNat 64 m.length % 64) rfl rem (by omega) (by decide)
    first | rw [wide] | rw [narrow]
    rw [if_pos (by simp; omega), Int.toNat_natCast, padded, e]
    refine ⟨d'.1, ?_, kind⟩
    dsimp only [Vergo.Run.bind]
    rw [nx, kind, now]
    simp [sha256, stateBytes, wordBytes, vec, Callee2.Callee0.Callee2.implementation, -BitVec.toNat_ushiftRight]
  · rw [if_neg first]
    obtain ⟨d', e, kind, nx, now⟩ := written (120 - m.length % 64) (by omega)
    have ⟨wide, narrow⟩ := place 120 (m.length % 64) 120 (BitVec.ofNat 64 m.length % 64) rfl rem (by omega) (by decide)
    first | rw [wide] | rw [narrow]
    rw [if_pos (by simp; omega), Int.toNat_natCast, padded, e]
    refine ⟨d'.1, ?_, kind⟩
    dsimp only [Vergo.Run.bind]
    rw [nx, kind, now]
    simp [sha256, stateBytes, wordBytes, vec, Callee2.Callee0.Callee2.implementation, -BitVec.toNat_ushiftRight]

theorem summed (d : GoRecords.«Digest») (m : List Byte) (fuel : Nat) (enough : cost 72 ≤ fuel)
    (knows : Knows d m (BitVec.ofNat 64 m.length)) :
    ran2 (Callee2.implementation d [] fuel) = .done (sha256 m) := by
  obtain ⟨d', e, kind⟩ := checked d m fuel enough knows
  unfold Callee2.implementation
  rw [e]
  dsimp only [Callee2.ran0, Vergo.Run.bind]
  rw [if_neg (by simp [kind]), List.nil_append]
  generalize sha256 m = sum
  rfl

theorem started : ∃ d, Callee0.implementation = .done d ∧ Knows d [] 0 := by
  have reset : Callee0.Callee0.implementation ⟨Vector.replicate 8 0, [], 0, 0, false⟩ = .done ⟨vec initial, [], 0, 0, false⟩ := by
    unfold Callee0.Callee0.implementation
    dsimp only
    rw [if_neg (by decide)]
    have := Block.replaced (Vector.replicate 8 0) initial
    dsimp only [initial] at this
    rw [this]
    rfl
  refine ⟨_, by rw [Callee0.implementation, reset]; rfl, rfl, rfl, 0, [], [], rfl, rfl, by decide, rfl, rfl, rfl⟩

def sums (pieces : List (List Byte)) (i : Nat) : List (List Byte) :=
  (List.range i).map fun i => sha256 (pieces.take (i + 1)).flatten

theorem pieces_loop (pieces : List (List Byte)) (budget : Nat) (few : pieces.length < Target.intLimit)
    (short : ∀ p ∈ pieces, p.length < Target.intLimit) (small : cost 72 ≤ budget) (enough : ∀ p ∈ pieces, cost p.length ≤ budget) :
    ∀ (fuel i : Nat) (d : GoRecords.«Digest»), i ≤ pieces.length → pieces.length - i < fuel →
      Knows d (pieces.take i).flatten (BitVec.ofNat 64 (pieces.take i).flatten.length) →
      run pieces budget fuel (sums pieces i) d ((i : Int) - 1) pieces.length = .done (sums pieces pieces.length) := by
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro i d inside steps knows
    rw [run, step]
    have next (w : Nat) (wide : 2 * Target.intLimit ≤ 2 ^ w) : (BitVec.ofInt w (1 + ((i : Int) - 1))).toInt = (i : Nat) := by
      rw [fits _ wide (by omega) (by omega)]; omega
    sized next
    by_cases more : i < pieces.length
    · rw [if_pos (by omega), if_pos (by omega), Int.toNat_natCast, List.getElem?_eq_getElem more, Option.getD_some]
      have member : pieces[i] ∈ pieces := List.getElem_mem more
      obtain ⟨d', e, knows⟩ := write d _ pieces[i] _ budget (short _ member) (enough _ member) knows
      have now : (pieces.take (i + 1)).flatten = (pieces.take i).flatten ++ pieces[i] := by
        rw [← List.take_append_getElem more, List.flatten_append]; simp
      rw [← BitVec.ofNat_add, ← List.length_append, ← now] at knows
      have sum := summed d' _ budget small knows
      rw [e]
      dsimp only [ran1, Vergo.Run.bind]
      rw [sum]
      dsimp only
      have := ih (i + 1) d' (by omega) (by omega) knows
      rw [show ((i + 1 : Nat) : Int) - 1 = i by omega, sums, List.range_succ, List.map_append] at this
      exact this
    · rw [if_neg (by omega), show i = pieces.length by omega]

theorem proved : Contract := by
  intro pieces few short
  have bound (p) (member : p ∈ pieces) : p.length ≤ pieces.flatten.length :=
    (List.sublist_flatten_of_mem member).length_le
  refine ⟨cost pieces.flatten.length + cost 72 + pieces.length + 1, fun fuel enough => ?_⟩
  obtain ⟨d, e, knows⟩ := started
  unfold implementation entry
  rw [e]
  have each : ∀ p ∈ pieces, cost p.length ≤ fuel := by
    intro p member
    have := bound p member
    unfold cost at *
    omega
  exact pieces_loop pieces fuel few short (by omega) each fuel 0 d (by omega) (by omega) knows
