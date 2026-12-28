import RuleArithmetic

/- Proofs about shifts and bit masks. Each bit of a result is a function of the
   bits of the inputs. This module computes these functions as decision trees
   and compares them. The theorems below say why that is right, and Lean's
   kernel repeats the computation, so nothing here has to be trusted. -/
namespace RuleBits

/-! ### Decision trees -/

/-- Asks for the inputs with the largest numbers first. -/
inductive Tree where
  | leaf (b : Bool)
  | node (v : Nat) (yes no : Tree)
  deriving Inhabited, Repr

namespace Tree

def eval (e : Nat → Bool) : Tree → Bool
  | leaf b => b
  | node v h l => bif e v then h.eval e else l.eval e

def same : Tree → Tree → Bool
  | leaf a, leaf b => a == b
  | node v h l, node w h' l' => Nat.beq v w && (same h h' && same l l')
  | _, _ => false

theorem same_eq : ∀ {t u : Tree}, same t u = true → t = u
  | leaf a, leaf b, h => by simp only [same, beq_iff_eq] at h; rw [h]
  | node v h l, node w h' l', e => by
    simp only [same, Bool.and_eq_true] at e
    rw [Nat.eq_of_beq_eq_true e.1, same_eq e.2.1, same_eq e.2.2]
  | leaf _, node .., h => by cases h
  | node .., leaf _, h => by cases h

def mk (v : Nat) (h l : Tree) : Tree := bif same h l then h else node v h l

theorem eval_mk (e : Nat → Bool) (v : Nat) (h l : Tree) :
    (mk v h l).eval e = bif e v then h.eval e else l.eval e := by
  unfold mk
  cases s : same h l
  · rfl
  · rw [same_eq s]; cases e v <;> rfl

def map (f : Bool → Bool) : Tree → Tree
  | leaf b => leaf (f b)
  | node v h l => mk v (map f h) (map f l)

theorem eval_map (e : Nat → Bool) (f : Bool → Bool) : ∀ t : Tree, (map f t).eval e = f (t.eval e)
  | leaf _ => rfl
  | node v h l => by
    simp only [map, eval_mk, eval, eval_map e f h, eval_map e f l]; cases e v <;> rfl

/-- Combine `node v` with another tree, given how to combine its branches. -/
def step (v : Nat) (jh jl : Tree → Tree) : Tree → Tree
  | leaf b => mk v (jh (leaf b)) (jl (leaf b))
  | node w h l =>
    bif Nat.beq w v then mk v (jh h) (jl l)
    else bif Nat.blt w v then mk v (jh (node w h l)) (jl (node w h l))
    else mk w (step v jh jl h) (step v jh jl l)

def join (f : Bool → Bool → Bool) : Tree → Tree → Tree
  | leaf a => map (f a)
  | node v h l => step v (join f h) (join f l)

theorem eval_step (e : Nat → Bool) (f : Bool → Bool → Bool) {v : Nat} {jh jl : Tree → Tree} {a b : Bool}
    (hh : ∀ u, (jh u).eval e = f a (u.eval e)) (hl : ∀ u, (jl u).eval e = f b (u.eval e)) :
    ∀ u, (step v jh jl u).eval e = f (bif e v then a else b) (u.eval e)
  | leaf _ => by simp only [step, eval_mk, hh, hl]; cases e v <;> rfl
  | node w h l => by
    have ih := eval_step e f (v := v) hh hl h
    have il := eval_step e f (v := v) hh hl l
    unfold step
    cases s : Nat.beq w v
    · cases Nat.blt w v
      · simp only [cond_false, eval_mk, ih, il, eval]; cases e w <;> rfl
      · simp only [cond_false, cond_true, eval_mk, hh, hl]; cases e v <;> rfl
    · have := Nat.eq_of_beq_eq_true s; subst this
      simp only [cond_true, eval_mk, hh, hl, eval]; cases e w <;> rfl

theorem eval_join (e : Nat → Bool) (f : Bool → Bool → Bool) : ∀ t u : Tree, (join f t u).eval e = f (t.eval e) (u.eval e)
  | leaf _, u => eval_map e _ u
  | node _ h l, u => eval_step e f (eval_join e f h) (eval_join e f l) u

def size : Tree → Nat
  | leaf _ => 1
  | node _ h l => h.size + l.size + 1

/-- `c` chooses between `t` and `u`. -/
def pick (c t u : Tree) : Tree := join or (join and c t) (join (fun a b => !a && b) c u)

theorem eval_pick (e : Nat → Bool) (c t u : Tree) : (pick c t u).eval e = bif c.eval e then t.eval e else u.eval e := by
  simp only [pick, eval_join]; cases c.eval e <;> simp

/-- Whether at least two are true. -/
def most (t u c : Tree) : Tree := join or (join and t u) (join and c (join or t u))

theorem eval_most (e : Nat → Bool) (t u c : Tree) : (most t u c).eval e = Bool.atLeastTwo (t.eval e) (u.eval e) (c.eval e) := by
  simp only [most, eval_join]; cases t.eval e <;> cases u.eval e <;> cases c.eval e <;> rfl

end Tree
open Tree

/-! ### Lists of trees, one for each bit from the lowest -/

def sameL : List Tree → List Tree → Bool
  | [], [] => true
  | t :: ts, u :: us => same t u && sameL ts us
  | _, _ => false

theorem sameL_eq : ∀ {ts us : List Tree}, sameL ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
    simp only [sameL, Bool.and_eq_true] at h; rw [same_eq h.1, sameL_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- What bit `i` of the list is. -/
def bit (e : Nat → Bool) (ts : List Tree) (i : Nat) : Bool := (ts.getD i (leaf false)).eval e

theorem bit_nil (e : Nat → Bool) (i : Nat) : bit e [] i = false := rfl
theorem bit_zero (e : Nat → Bool) (t : Tree) (ts : List Tree) : bit e (t :: ts) 0 = t.eval e := rfl
theorem bit_succ (e : Nat → Bool) (t : Tree) (ts : List Tree) (i : Nat) : bit e (t :: ts) (i + 1) = bit e ts i := by
  simp [bit]

theorem bit_high (e : Nat → Bool) : ∀ {ts : List Tree} {i : Nat}, ts.length ≤ i → bit e ts i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | t :: ts, i + 1, h => by rw [bit_succ]; exact bit_high e (by simpa using h)

/-- Exactly `n` bits, with `pad` after the last one. -/
def fit (pad : Tree) : Nat → List Tree → List Tree
  | 0, _ => []
  | n + 1, [] => pad :: fit pad n []
  | n + 1, t :: ts => t :: fit pad n ts

theorem fit_length (pad : Tree) : ∀ n ts, (fit pad n ts).length = n
  | 0, _ => rfl
  | n + 1, [] => by simp [fit, fit_length pad n]
  | n + 1, _ :: ts => by simp [fit, fit_length pad n]

theorem bit_fit (e : Nat → Bool) (pad : Tree) : ∀ (n : Nat) (ts : List Tree) (i : Nat),
    bit e (fit pad n ts) i = (decide (i < n) && if i < ts.length then bit e ts i else pad.eval e)
  | 0, _, _ => by simp [fit, bit_nil]
  | n + 1, [], 0 => by simp [fit, bit_zero]
  | n + 1, [], i + 1 => by rw [fit, bit_succ, bit_fit e pad n]; simp
  | n + 1, t :: ts, 0 => by simp [fit, bit_zero]
  | n + 1, t :: ts, i + 1 => by rw [fit, bit_succ, bit_fit e pad n, bit_succ]; simp

/-- Bits above the last one are zero. -/
theorem bit_fit_low (e : Nat → Bool) (n : Nat) (ts : List Tree) (i : Nat) :
    bit e (fit (leaf false) n ts) i = (decide (i < n) && bit e ts i) := by
  rw [bit_fit]
  by_cases h : i < ts.length
  · simp [h]
  · simp [h, bit_high e (Nat.le_of_not_lt h), eval]

def zipL (f : Bool → Bool → Bool) : List Tree → List Tree → List Tree
  | t :: ts, u :: us => join f t u :: zipL f ts us
  | _, _ => []

theorem zipL_length (f : Bool → Bool → Bool) : ∀ {ts us : List Tree}, ts.length = us.length → (zipL f ts us).length = ts.length
  | [], _, _ => by simp [zipL]
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by simp [zipL, zipL_length f (by simpa using h)]

theorem bit_zipL (e : Nat → Bool) (f : Bool → Bool → Bool) : ∀ {ts us : List Tree}, ts.length = us.length → ∀ i,
    i < ts.length → bit e (zipL f ts us) i = f (bit e ts i) (bit e us i)
  | t :: ts, u :: us, _, 0, _ => by simp [zipL, bit_zero, eval_join]
  | t :: ts, u :: us, h, i + 1, k => by
    simp only [zipL, bit_succ]; exact bit_zipL e f (by simpa using h) i (by simpa using k)
  | [], _, _, _, k => by simp at k
  | _ :: _, [], h, _, _ => by simp at h

def notL (ts : List Tree) : List Tree := ts.map (Tree.map not)

theorem bit_notL (e : Nat → Bool) : ∀ (ts : List Tree) (i : Nat), i < ts.length → bit e (notL ts) i = !bit e ts i
  | t :: ts, 0, _ => by simp [notL, bit_zero, eval_map]
  | t :: ts, i + 1, h => by
    have := bit_notL e ts i (by simpa using h)
    simpa [notL, bit_succ] using this
  | [], _, h => by simp at h

theorem bit_drop (e : Nat → Bool) (ts : List Tree) (k i : Nat) : bit e (ts.drop k) i = bit e ts (k + i) := by
  simp [bit, List.getD_eq_getElem?_getD, List.getElem?_drop]

def shiftL (k : Nat) (ts : List Tree) : List Tree := List.replicate k (leaf false) ++ ts

theorem bit_shiftL (e : Nat → Bool) (ts : List Tree) : ∀ (k i : Nat), bit e (shiftL k ts) i = (decide (k ≤ i) && bit e ts (i - k))
  | 0, i => by simp [shiftL]
  | k + 1, 0 => by simp [shiftL, List.replicate_succ, bit_zero, eval]
  | k + 1, i + 1 => by
    have := bit_shiftL e ts k i
    simp only [shiftL, List.replicate_succ, List.cons_append, bit_succ] at this ⊢
    rw [this]; simp

def litL : Nat → Nat → List Tree
  | 0, _ => []
  | w + 1, n => leaf (Nat.beq (n % 2) 1) :: litL w (n / 2)

theorem litL_length : ∀ w n, (litL w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [litL, litL_length w]

theorem bit_litL (e : Nat → Bool) : ∀ (w n i : Nat), bit e (litL w n) i = (decide (i < w) && n.testBit i)
  | 0, _, _ => by simp [litL, bit_nil]
  | w + 1, n, 0 => by
    simp only [litL, bit_zero, eval, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] <;> simp <;> rfl
  | w + 1, n, i + 1 => by rw [litL, bit_succ, bit_litL e w, Nat.testBit_add_one]; simp

/-- Input number `j` of `c`. Its bit `i` has the number `i * c + j`. -/
def varL (c j : Nat) : Nat → Nat → List Tree
  | 0, _ => []
  | w + 1, i => node (i * c + j) (leaf true) (leaf false) :: varL c j w (i + 1)

theorem varL_length (c j : Nat) : ∀ w i, (varL c j w i).length = w
  | 0, _ => rfl
  | w + 1, i => by simp [varL, varL_length c j w]

theorem bit_varL (e : Nat → Bool) (c j : Nat) : ∀ (w k i : Nat), bit e (varL c j w k) i = (decide (i < w) && e ((k + i) * c + j))
  | 0, _, _ => by simp [varL, bit_nil]
  | w + 1, k, 0 => by simp [varL, bit_zero, eval]
  | w + 1, k, i + 1 => by
    rw [varL, bit_succ, bit_varL e c j w]; simp [show k + 1 + i = k + (i + 1) by omega]

/-- The inputs of the trees: all bit 0, then all bit 1, and so on. -/
def inputs (fs : List (Nat → Bool)) (v : Nat) : Bool :=
  fs.getD (v % fs.length) (fun _ => false) (v / fs.length)

theorem inputs_at (fs : List (Nat → Bool)) {f : Nat → Bool} {j : Nat} (h : fs[j]? = some f) (i : Nat) :
    inputs fs (i * fs.length + j) = f i := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  have : (i * fs.length + j) % fs.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have : (i * fs.length + j) / fs.length = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  simp [inputs, *]

def addL (c : Tree) : List Tree → List Tree → List Tree
  | t :: ts, u :: us => join xor t (join xor u c) :: addL (most t u c) ts us
  | _, _ => []

def carryL (c : Tree) : List Tree → List Tree → Tree
  | t :: ts, u :: us => carryL (most t u c) ts us
  | _, _ => c

/-- Whether `os` are the sums and `ds` the carries, each computed from the ones
before. The kernel then never has to compute a long chain at once. -/
def addsTo (c : Tree) : List Tree → List Tree → List Tree → List Tree → Bool
  | t :: ts, u :: us, o :: os, d :: ds =>
    same o (join xor t (join xor u c)) && (same d (most t u c) && addsTo d ts us os ds)
  | [], [], [], [] => true
  | _, _, _, _ => false

theorem addsTo_eq : ∀ {c : Tree} {ts us os ds : List Tree}, addsTo c ts us os ds = true →
    addL c ts us = os ∧ carryL c ts us = ds.getLastD c
  | c, t :: ts, u :: us, o :: os, d :: ds, h => by
    simp only [addsTo, Bool.and_eq_true] at h
    have := addsTo_eq h.2.2
    simp only [addL, carryL, ← same_eq h.1, ← same_eq h.2.1, this, List.getLastD_cons, and_self]
  | _, [], [], [], [], _ => ⟨rfl, rfl⟩
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by simp [addsTo] at h
  | _, [], [], _ :: _, _, h | _, [], [], [], _ :: _, h => by simp [addsTo] at h
  | _, _ :: _, _ :: _, [], _, h | _, _ :: _, _ :: _, _ :: _, [], h => by simp [addsTo] at h

theorem addsTo_sum {c : Tree} {ts us os ds : List Tree} (h : addsTo c ts us os ds = true) : addL c ts us = os := (addsTo_eq h).1
theorem addsTo_carry {c : Tree} {ts us os ds : List Tree} (h : addsTo c ts us os ds = true) :
    carryL c ts us = ds.getLastD c := (addsTo_eq h).2

theorem addL_length : ∀ (c : Tree) {ts us : List Tree}, ts.length = us.length → (addL c ts us).length = ts.length
  | _, [], _, _ => by simp [addL]
  | _, _ :: _, [], h => by simp at h
  | c, t :: _, u :: _, h => by simp [addL, addL_length (most t u c) (by simpa using h)]

theorem bit_addL (e : Nat → Bool) {w : Nat} (x y : BitVec w) (b : Bool) : ∀ (ts us : List Tree) (c : Tree) (k : Nat),
    ts.length = us.length → c.eval e = BitVec.carry k x y b →
    (∀ i, i < ts.length → bit e ts i = x.getLsbD (k + i)) → (∀ i, i < us.length → bit e us i = y.getLsbD (k + i)) →
    (carryL c ts us).eval e = BitVec.carry (k + ts.length) x y b ∧
    ∀ i, i < ts.length → bit e (addL c ts us) i = (x.getLsbD (k + i) ^^ (y.getLsbD (k + i) ^^ BitVec.carry (k + i) x y b))
  | [], [], c, k, _, hc, _, _ => ⟨by simpa [carryL] using hc, fun i h => by simp at h⟩
  | t :: ts, u :: us, c, k, hl, hc, ht, hu => by
    have t0 := ht 0 (by simp); have u0 := hu 0 (by simp)
    simp only [bit_zero, Nat.add_zero] at t0 u0
    have next := bit_addL e x y b ts us (most t u c) (k + 1) (by simpa using hl)
      (by rw [eval_most, BitVec.carry_succ, t0, u0, hc])
      (fun i h => by have := ht (i + 1) (by simpa using h); rwa [bit_succ, show k + (i + 1) = k + 1 + i by omega] at this)
      (fun i h => by have := hu (i + 1) (by simpa using h); rwa [bit_succ, show k + (i + 1) = k + 1 + i by omega] at this)
    refine ⟨?_, fun i h => ?_⟩
    · rw [carryL, next.1]; simp [Nat.add_assoc, Nat.add_comm 1]
    · cases i with
      | zero => simp [addL, bit_zero, eval_join, t0, u0, hc]
      | succ i =>
        have := next.2 i (by simpa using h)
        rw [addL, bit_succ, this]; simp [Nat.add_assoc, Nat.add_comm 1]
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h

/-! ### What the trees say about words, numbers and conditions -/

def Word (e : Nat → Bool) (ts : List Tree) {w : Nat} (x : BitVec w) : Prop :=
  ts.length = w ∧ ∀ i, i < w → bit e ts i = x.getLsbD i

def Number (e : Nat → Bool) (ts : List Tree) (n : Nat) : Prop := ∀ i, bit e ts i = n.testBit i

/-- The last bit is the sign. -/
def Signed (e : Nat → Bool) (ts : List Tree) (z : Int) : Prop :=
  ∃ x : BitVec ts.length, Word e ts x ∧ x.toInt = z

def Holds (e : Nat → Bool) (t : Tree) (p : Prop) : Prop := t.eval e = true ↔ p

section
variable {e : Nat → Bool} {ts us : List Tree} {w : Nat} {x y : BitVec w} {n m : Nat} {a b : Int} {t u : Tree} {p q : Prop}

theorem Word.cast (h : Word e ts x) (s : sameL us ts = true) : Word e us x := sameL_eq s ▸ h
theorem Number.cast (h : Number e ts n) (s : sameL us ts = true) : Number e us n := sameL_eq s ▸ h
theorem Signed.cast (h : Signed e ts a) (s : sameL us ts = true) : Signed e us a := sameL_eq s ▸ h
theorem Holds.cast (h : Holds e t p) (s : same u t = true) : Holds e u p := same_eq s ▸ h

theorem Word.all (h : Word e ts x) (i : Nat) : bit e ts i = x.getLsbD i := by
  by_cases k : i < w
  · exact h.2 i k
  · rw [bit_high e (by rw [h.1]; omega), BitVec.getLsbD_of_ge x i (by omega)]

theorem Word.of (h : ts.length = w) (k : ∀ i, i < w → bit e ts i = x.getLsbD i) : Word e ts x := ⟨h, k⟩

/-! Words -/

theorem Word.lit (n : Nat) : Word e (litL w n) (BitVec.ofNat w n) :=
  .of (litL_length w n) fun i h => by rw [bit_litL, BitVec.getLsbD_ofNat]

theorem Word.input (fs : List (Nat → Bool)) (x : BitVec w) {c j : Nat} (hc : fs.length = c) (h : fs[j]? = some x.getLsbD) :
    Word (inputs fs) (varL c j w 0) x :=
  .of (varL_length ..) fun i k => by subst hc; rw [bit_varL, Nat.zero_add, inputs_at fs h]; simp [k]

theorem Word.and (h : Word e ts x) (k : Word e us y) : Word e (zipL Bool.and ts us) (x &&& y) :=
  .of (by rw [zipL_length _ (h.1.trans k.1.symm), h.1]) fun i l => by
    rw [bit_zipL e _ (h.1.trans k.1.symm) i (h.1 ▸ l), h.all, k.all, BitVec.getLsbD_and]
theorem Word.or (h : Word e ts x) (k : Word e us y) : Word e (zipL Bool.or ts us) (x ||| y) :=
  .of (by rw [zipL_length _ (h.1.trans k.1.symm), h.1]) fun i l => by
    rw [bit_zipL e _ (h.1.trans k.1.symm) i (h.1 ▸ l), h.all, k.all, BitVec.getLsbD_or]
theorem Word.xor (h : Word e ts x) (k : Word e us y) : Word e (zipL Bool.xor ts us) (x ^^^ y) :=
  .of (by rw [zipL_length _ (h.1.trans k.1.symm), h.1]) fun i l => by
    rw [bit_zipL e _ (h.1.trans k.1.symm) i (h.1 ▸ l), h.all, k.all, BitVec.getLsbD_xor]
theorem Word.not (h : Word e ts x) : Word e (notL ts) (~~~x) :=
  .of (by simp [notL, h.1]) fun i l => by
    rw [bit_notL e _ i (h.1 ▸ l), h.all, BitVec.getLsbD_not]; simp [l]

theorem Word.adder (h : Word e ts x) (k : Word e us y) (c : Bool) :
    (carryL (leaf c) ts us).eval e = BitVec.carry w x y c ∧
      Word e (addL (leaf c) ts us) (x + y + BitVec.setWidth w (BitVec.ofBool c)) := by
  have l := h.1.trans k.1.symm
  have := bit_addL e x y c ts us (leaf c) 0 l (by simp [eval, BitVec.carry_zero])
    (fun i _ => by rw [Nat.zero_add]; exact h.all i) (fun i _ => by rw [Nat.zero_add]; exact k.all i)
  refine ⟨by rw [this.1, h.1, Nat.zero_add], .of (by rw [addL_length _ l, h.1]) fun i hi => ?_⟩
  rw [this.2 i (h.1 ▸ hi), Nat.zero_add, BitVec.getLsbD_add_add_bool hi]

theorem Word.add (h : Word e ts x) (k : Word e us y) : Word e (addL (leaf false) ts us) (x + y) := by
  have := (h.adder k false).2; simpa using this

theorem Word.sub (h : Word e ts x) (k : Word e us y) : Word e (addL (leaf true) ts (notL us)) (x - y) := by
  have := (h.adder k.not true).2
  have s : x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) = x - y := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp [BitVec.ofBool]
  rwa [s] at this

theorem Word.neg (h : Word e ts x) : Word e (addL (leaf true) (litL w 0) (notL ts)) (-x) := by
  have := (Word.lit (e := e) (w := w) 0).sub h; simpa using this

theorem Word.shl (h : Word e ts x) (k : Nat) : Word e (fit (leaf false) w (shiftL k ts)) (x <<< k) :=
  .of (fit_length ..) fun i l => by
    rw [bit_fit_low, bit_shiftL, h.all, BitVec.getLsbD_shiftLeft]
    by_cases hk : k ≤ i <;> simp [l, hk, Nat.not_lt]

theorem Word.shr (h : Word e ts x) (k : Nat) : Word e (fit (leaf false) w (ts.drop k)) (x >>> k) :=
  .of (fit_length ..) fun i l => by
    rw [bit_fit_low, bit_drop, h.all, BitVec.getLsbD_ushiftRight]; simp [l]

theorem Word.setWidth (h : Word e ts x) (v : Nat) : Word e (fit (leaf false) v ts) (x.setWidth v) :=
  .of (fit_length ..) fun i l => by rw [bit_fit_low, h.all, BitVec.getLsbD_setWidth]

def signOf (ts : List Tree) : Tree := ts.getLastD (leaf false)

theorem Word.sign (h : Word e ts x) : (signOf ts).eval e = x.msb := by
  have : (signOf ts).eval e = bit e ts (ts.length - 1) := by
    simp only [signOf, bit, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  rw [this, h.all, h.1, BitVec.msb_eq_getLsbD_last]

def signedFit (n : Nat) (ts : List Tree) : List Tree := fit (signOf ts) n ts

theorem Word.signExtend (h : Word e ts x) (v : Nat) : Word e (signedFit v ts) (x.signExtend v) :=
  .of (fit_length ..) fun i l => by
    rw [signedFit, bit_fit, h.1, h.all, h.sign, BitVec.getLsbD_signExtend]

def iteL (c : Tree) (ts us : List Tree) : List Tree :=
  match ts, us with
  | t :: ts, u :: us => Tree.pick c t u :: iteL c ts us
  | _, _ => []

theorem iteL_length (c : Tree) : ∀ {ts us : List Tree}, ts.length = us.length → (iteL c ts us).length = ts.length
  | [], _, _ => by simp [iteL]
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by simp [iteL, iteL_length c (by simpa using h)]

theorem bit_iteL (c : Tree) : ∀ {ts us : List Tree}, ts.length = us.length → ∀ i,
    bit e (iteL c ts us) i = bif c.eval e then bit e ts i else bit e us i
  | [], [], _, _ => by simp [iteL, bit_nil]
  | t :: ts, u :: us, _, 0 => by simp [iteL, bit_zero, eval_pick]
  | t :: ts, u :: us, h, i + 1 => by simp only [iteL, bit_succ]; exact bit_iteL c (by simpa using h) i
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem Word.ite [Decidable p] (c : Holds e t p) (h : Word e ts x) (k : Word e us y) :
    Word e (iteL t ts us) (if p then x else y) :=
  .of (by rw [iteL_length _ (h.1.trans k.1.symm), h.1]) fun i l => by
    rw [bit_iteL _ (h.1.trans k.1.symm)]
    by_cases hp : p
    · simp [c.2 hp, hp, h.all]
    · have : t.eval e = false := Bool.eq_false_iff.2 fun g => hp (c.1 g)
      simp [this, hp, k.all]

/-! Numbers -/

theorem Number.lt (h : Number e ts n) {v : Nat} (hv : ts.length ≤ v) : n < 2 ^ v :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [← h i, bit_high e (by omega)]

theorem Number.word (h : Number e ts n) (v : Nat) : Word e (fit (leaf false) v ts) (BitVec.ofNat v n) :=
  .of (fit_length ..) fun i l => by rw [bit_fit_low, h i, BitVec.getLsbD_ofNat]

theorem Word.number (h : Word e ts x) : Number e ts x.toNat := fun i => by rw [h.all, BitVec.testBit_toNat]

theorem Number.ofFits {v : Nat} (h : Word e ts (BitVec.ofNat v n)) (k : n < 2 ^ v) : Number e ts n := by
  have := h.number; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k] at this

theorem Number.lit (n : Nat) (v : Nat) (h : Nat.blt n (2 ^ v) = true) : Number e (litL v n) n :=
  .ofFits (.lit n) (by simpa [Nat.blt_eq] using h)

theorem Number.input (fs : List (Nat → Bool)) (n : Nat) {v c j : Nat} (hc : fs.length = c) (h : fs[j]? = some n.testBit) (k : n < 2 ^ v) :
    Number (inputs fs) (varL c j v 0) n := fun i => by
  subst hc
  rw [bit_varL, Nat.zero_add, inputs_at fs h]
  by_cases hi : i < v
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))]

def wide (ts us : List Tree) : Nat := Nat.max ts.length us.length

theorem wide_left (ts us : List Tree) : ts.length ≤ wide ts us := Nat.le_max_left ..
theorem wide_right (ts us : List Tree) : us.length ≤ wide ts us := Nat.le_max_right ..

/-- Two numbers as words of the same width. -/
theorem Number.fit (h : Number e ts n) (v : Nat) (k : ts.length ≤ v) :
    Word e (fit (leaf false) v ts) (BitVec.ofNat v n) ∧ (BitVec.ofNat v n).toNat = n :=
  ⟨h.word v, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.lt k)]⟩

theorem Number.and (h : Number e ts n) (k : Number e us m) :
    Number e (zipL Bool.and (RuleBits.fit (leaf false) (wide ts us) ts) (RuleBits.fit (leaf false) (wide ts us) us)) (n &&& m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  have := (a.and b).number; rwa [BitVec.toNat_and, a', b'] at this
theorem Number.or (h : Number e ts n) (k : Number e us m) :
    Number e (zipL Bool.or (RuleBits.fit (leaf false) (wide ts us) ts) (RuleBits.fit (leaf false) (wide ts us) us)) (n ||| m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  have := (a.or b).number; rwa [BitVec.toNat_or, a', b'] at this
theorem Number.xor (h : Number e ts n) (k : Number e us m) :
    Number e (zipL Bool.xor (RuleBits.fit (leaf false) (wide ts us) ts) (RuleBits.fit (leaf false) (wide ts us) us)) (n ^^^ m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  have := (a.xor b).number; rwa [BitVec.toNat_xor, a', b'] at this

theorem Number.shr (h : Number e ts n) (k : Nat) : Number e (ts.drop k) (n >>> k) := fun i => by
  rw [bit_drop, h, Nat.testBit_shiftRight]
theorem Number.shl (h : Number e ts n) (k : Nat) : Number e (shiftL k ts) (n <<< k) := fun i => by
  rw [bit_shiftL, h, Nat.testBit_shiftLeft]
theorem Number.div (h : Number e ts n) (k : Nat) (s : Nat.beq m (2 ^ k) = true) : Number e (ts.drop k) (n / m) := by
  rw [Nat.eq_of_beq_eq_true s, ← Nat.shiftRight_eq_div_pow]; exact h.shr k
theorem Number.mul (h : Number e ts n) (k : Nat) (s : Nat.beq m (2 ^ k) = true) : Number e (shiftL k ts) (n * m) := by
  rw [Nat.eq_of_beq_eq_true s, ← Nat.shiftLeft_eq]; exact h.shl k
theorem Number.mul' (h : Number e ts n) (k : Nat) (s : Nat.beq m (2 ^ k) = true) : Number e (shiftL k ts) (m * n) := by
  rw [Nat.mul_comm]; exact h.mul k s
theorem Number.mod (h : Number e ts n) (k : Nat) (s : Nat.beq m (2 ^ k) = true) : Number e (RuleBits.fit (leaf false) k ts) (n % m) := fun i => by
  rw [Nat.eq_of_beq_eq_true s, bit_fit_low, h, Nat.testBit_mod_two_pow]

theorem Number.add (h : Number e ts n) (k : Number e us m) :
    Number e (addL (leaf false) (RuleBits.fit (leaf false) (wide ts us + 1) ts) (RuleBits.fit (leaf false) (wide ts us + 1) us)) (n + m) := by
  have hn := h.lt (wide_left ts us); have hm := k.lt (wide_right ts us)
  have := (h.word (wide ts us + 1)).add (k.word (wide ts us + 1))
  rw [← BitVec.ofNat_add] at this
  exact .ofFits this (by rw [Nat.pow_succ]; omega)

theorem Number.less (h : Number e ts n) (k : Number e us m) :
    Holds e (Tree.map Bool.not (carryL (leaf true) (RuleBits.fit (leaf false) (wide ts us) ts) (notL (RuleBits.fit (leaf false) (wide ts us) us)))) (n < m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  unfold Holds
  rw [eval_map, (a.adder b.not true).1, ← BitVec.ult_eq_not_carry, BitVec.ult_eq_decide, decide_eq_true_eq, a', b']

theorem Number.ite [Decidable p] (c : Holds e t p) (h : Number e ts n) (k : Number e us m) :
    Number e (iteL t (RuleBits.fit (leaf false) (wide ts us) ts) (RuleBits.fit (leaf false) (wide ts us) us)) (if p then n else m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  have := (Word.ite c a b).number
  split at this <;> simp_all

theorem Number.min (h : Number e ts (if n ≤ m then n else m)) : Number e ts (min n m) := by rw [Nat.min_def]; exact h

/-- A Go index is a signed word, and its place in a list is a natural number. -/
theorem Number.index {x : BitVec w} (h : Number e ts (if x.toNat < 2 ^ (w - 1) then x.toNat else 0)) :
    Number e ts x.toInt.toNat := by
  have : x.toInt.toNat = if x.toNat < 2 ^ (w - 1) then x.toNat else 0 := by
    have lt := x.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    cases w with
    | zero => simp at lt; simp [lt]
    | succ w =>
      have : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
      have big : ((2 ^ (w + 1) : Nat) : Int) = 2 * ((2 ^ w : Nat) : Int) := by rw [this]; rfl
      simp only [Nat.add_sub_cancel]
      split <;> split <;> omega
  rw [this]; exact h

/-- Subtraction of natural numbers stops at zero. -/
theorem Number.sub (h : Number e ts n) (k : Number e us m) :
    Number e (iteL (Tree.map Bool.not (carryL (leaf true) (RuleBits.fit (leaf false) (wide ts us) ts) (notL (RuleBits.fit (leaf false) (wide ts us) us))))
      (litL (wide ts us) 0)
      (addL (leaf true) (RuleBits.fit (leaf false) (wide ts us) ts) (notL (RuleBits.fit (leaf false) (wide ts us) us)))) (n - m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  have r := (Word.ite (h.less k) (Word.lit 0) (a.sub b)).number
  have hm := (h.lt (wide_left ts us)); have := (k.lt (wide_right ts us))
  split at r
  · rw [show n - m = 0 by omega]; simpa using r
  · rw [BitVec.toNat_sub, a', b'] at r
    rwa [show (2 ^ wide ts us - m + n) % 2 ^ wide ts us = n - m by
      rw [show 2 ^ wide ts us - m + n = (n - m) + 2 ^ wide ts us by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at r

/-! Shifts by an unknown number of bits: shift by one bit, two bits, four bits
and so on, if the distance has that bit. -/

def shiftsL (w : Nat) (left : Bool) (s : Nat) (ts : List Tree) : List Tree → List Tree
  | [] => ts
  | k :: ks => shiftsL w left (2 * s) (iteL k (fit (leaf false) w (bif left then shiftL (Nat.min s w) ts else ts.drop s)) ts) ks

/-- Whether `rs` are the results of each of these shifts. -/
def shiftsTo (w : Nat) (left : Bool) (s : Nat) (ts : List Tree) : List Tree → List (List Tree) → Bool
  | [], [] => true
  | k :: ks, r :: rs => sameL r (iteL k (fit (leaf false) w (bif left then shiftL (Nat.min s w) ts else ts.drop s)) ts) && shiftsTo w left (2 * s) r ks rs
  | _, _ => false

theorem shiftsTo_eq {w : Nat} {left : Bool} : ∀ {s : Nat} {ts ks : List Tree} {rs : List (List Tree)},
    shiftsTo w left s ts ks rs = true → shiftsL w left s ts ks = rs.getLastD ts
  | _, _, [], [], _ => rfl
  | s, ts, k :: ks, r :: rs, h => by
    simp only [shiftsTo, Bool.and_eq_true] at h
    rw [shiftsL, ← sameL_eq h.1, shiftsTo_eq h.2, List.getLastD_cons]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [shiftsTo] at h

def shifted (left : Bool) (x : BitVec w) (n : Nat) : BitVec w := bif left then x <<< n else x >>> n

theorem shifted_add (left : Bool) (x : BitVec w) (n m : Nat) : shifted left (shifted left x n) m = shifted left x (n + m) := by
  cases left
  · exact (BitVec.shiftRight_add x n m).symm
  · exact (BitVec.shiftLeft_add x n m).symm

theorem Word.shifts (left : Bool) : ∀ {ks ts : List Tree} {x : BitVec w} {n : Nat} (s : Nat), Word e ts x → Number e ks n →
    Word e (shiftsL w left s ts ks) (shifted left x (s * n))
  | [], ts, x, n, s, h, k => by
    have : n = 0 := by have := k.lt (Nat.le_refl _); simpa using this
    subst this
    have : shifted left x (s * 0) = x := by cases left <;> simp [shifted]
    rw [this]; exact h
  | t :: ks, ts, x, n, s, h, k => by
    have low : Holds e t (n % 2 = 1) := by
      have := k 0; rw [bit_zero, Nat.testBit_zero] at this
      unfold Holds; rw [this, decide_eq_true_eq]
    have rest : Number e ks (n / 2) := fun i => by
      have := k (i + 1); rwa [bit_succ, Nat.testBit_add_one] at this
    have one : Word e (RuleBits.fit (leaf false) w (bif left then shiftL (Nat.min s w) ts else ts.drop s)) (shifted left x s) := by
      cases left
      · exact h.shr s
      · have := h.shl (Nat.min s w)
        rcases Nat.le_total s w with l | l
        · rwa [show Nat.min s w = s from Nat.min_eq_left l] at this ⊢
        · rw [show Nat.min s w = w from Nat.min_eq_right l] at this ⊢
          have zero : shifted true x s = x <<< w := by
            show x <<< s = x <<< w
            rw [BitVec.shiftLeft_eq_zero l, BitVec.shiftLeft_eq_zero (Nat.le_refl w)]
          rw [zero]; exact this
    have all := Word.shifts left (2 * s) (Word.ite low one h) rest
    have : shifted left (if n % 2 = 1 then shifted left x s else x) (2 * s * (n / 2)) = shifted left x (s * n) := by
      have half := Nat.div_add_mod n 2
      split
      · rw [shifted_add]; congr 1
        rename_i o; rw [o] at half
        calc s + 2 * s * (n / 2) = s * (2 * (n / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 s, Nat.mul_assoc, Nat.add_comm]
          _ = s * n := by rw [half]
      · congr 1
        rename_i o
        have : n % 2 = 0 := by omega
        rw [this] at half
        rw [Nat.mul_comm 2 s, Nat.mul_assoc]; congr 1
    rw [this] at all; exact all

theorem Word.shlBy (h : Word e ts x) (k : Number e us n) : Word e (shiftsL w true 1 ts us) (x <<< n) := by
  have := h.shifts true 1 k; rwa [Nat.one_mul] at this
theorem Word.shrBy (h : Word e ts x) (k : Number e us n) : Word e (shiftsL w false 1 ts us) (x >>> n) := by
  have := h.shifts false 1 k; rwa [Nat.one_mul] at this
theorem Number.shrBy (h : Number e ts m) (k : Number e us n) :
    Number e (shiftsL ts.length false 1 (RuleBits.fit (leaf false) ts.length ts) us) (m >>> n) := by
  obtain ⟨a, a'⟩ := h.fit _ (Nat.le_refl ts.length)
  have := (a.shrBy k).number; rwa [BitVec.toNat_ushiftRight, a'] at this

/-- An input whose bits come before those of the other inputs. A shift by an
unknown distance has small trees only if they ask for the distance first. -/
def early : Nat := 1000

theorem Number.inputEarly (fs : List (Nat → Bool)) (n : Nat) {v c j : Nat} (hc : fs.length = c)
    (h : fs[j]? = some (fun i => n.testBit (i - early))) (k : n < 2 ^ v) : Number (inputs fs) (varL c j v early) n := fun i => by
  subst hc
  rw [bit_varL, inputs_at fs h, Nat.add_sub_cancel_left]
  by_cases hi : i < v
  · simp [hi]
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))]

/-! Signed numbers -/

theorem Word.signed (h : Word e ts x) : Signed e ts x.toInt := by
  obtain ⟨rfl, _⟩ := id h; exact ⟨x, h, rfl⟩

theorem Signed.ofWord (h : Word e ts x) (k : x.toInt = a) : Signed e ts a := k ▸ h.signed

theorem Signed.word (h : Signed e ts a) (v : Nat) : Word e (signedFit v ts) (BitVec.ofInt v a) := by
  obtain ⟨x, h, rfl⟩ := h; exact h.signExtend v

theorem Signed.fit (h : Signed e ts a) (v : Nat) (k : ts.length ≤ v) :
    Word e (signedFit v ts) (BitVec.ofInt v a) ∧ (BitVec.ofInt v a).toInt = a := by
  refine ⟨h.word v, ?_⟩
  obtain ⟨x, h, rfl⟩ := h
  exact BitVec.toInt_signExtend_of_le k

theorem Signed.bounds (h : Signed e ts a) {v : Nat} (k : ts.length ≤ v) : -(2 ^ v : Nat) ≤ 2 * a ∧ 2 * a < (2 ^ v : Nat) := by
  obtain ⟨_, r⟩ := h.fit v k
  have lo := BitVec.le_two_mul_toInt (x := BitVec.ofInt v a); have hi := BitVec.two_mul_toInt_lt (x := BitVec.ofInt v a)
  rw [r] at lo hi
  constructor
  · simpa using lo
  · simpa using hi

theorem Signed.lit (a : Int) (v n : Nat) (h : (BitVec.ofNat v n).toInt = a) : Signed e (litL v n) a := .ofWord (.lit n) h

theorem Signed.input (fs : List (Nat → Bool)) (a : Int) {v c j : Nat} (hc : fs.length = c) (h : fs[j]? = some (BitVec.ofInt v a).getLsbD)
    (hv : 0 < v) (lo : -2 ^ (v - 1) ≤ a) (hi : a < 2 ^ (v - 1)) : Signed (inputs fs) (varL c j v 0) a :=
  .ofWord (.input fs _ hc h) (BitVec.toInt_ofInt_eq_self hv lo hi)

theorem Number.signed (h : Number e ts n) : Signed e (RuleBits.fit (leaf false) (ts.length + 1) ts) (n : Int) := by
  obtain ⟨a, a'⟩ := h.fit (ts.length + 1) (by omega)
  refine .ofWord a ?_
  rw [BitVec.toInt_eq_toNat_of_lt, a']
  rw [a', Nat.pow_succ]; have := h.lt (Nat.le_refl _); omega

theorem Signed.shr (h : Signed e ts a) (k : Nat) : Signed e (signedFit ts.length (ts.drop k ++ [signOf ts])) (a >>> k) := by
  obtain ⟨x, h, rfl⟩ := h
  refine .ofWord (x := x.sshiftRight k) (.of (fit_length ..) fun i l => ?_) BitVec.toInt_sshiftRight
  have last : signOf (ts.drop k ++ [signOf ts]) = signOf ts := by simp [signOf, List.getLastD_eq_getLast?]
  have more : bit e (ts.drop k ++ [signOf ts]) i = if k + i < ts.length then bit e ts (k + i) else
      if i = (ts.drop k).length then (signOf ts).eval e else false := by
    rw [← bit_drop]
    simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop]
    by_cases h1 : k + i < ts.length
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
      by_cases h2 : i = ts.length - k
      · simp [h2]
      · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl
  rw [signedFit, bit_fit, last, more, BitVec.getLsbD_sshiftRight, h.sign, h.all]
  simp only [List.length_append, List.length_drop, List.length_cons, List.length_nil]
  by_cases h1 : k + i < ts.length
  · simp [l, h1, show i < ts.length - k + (0 + 1) by omega]
  · by_cases h2 : i = ts.length - k
    · rw [decide_eq_true l, if_neg h1, if_pos h2, if_pos (show i < _ by omega), decide_eq_false (Nat.not_le.2 l)]; simp [h1]
    · rw [decide_eq_true l, if_neg h1, if_neg h2, if_neg (show ¬ i < _ by omega), decide_eq_false (Nat.not_le.2 l)]; simp [h1]

theorem small {v : Nat} {x : BitVec v} (z : Int) (h : x.toInt = z.bmod (2 ^ v)) (lo : -(2 ^ v : Nat) ≤ 2 * z) (hi : 2 * z < (2 ^ v : Nat)) :
    x.toInt = z := by
  rw [h]; apply Int.bmod_eq_of_le <;> omega

theorem Signed.add (h : Signed e ts a) (k : Signed e us b) :
    Signed e (addL (leaf false) (signedFit (wide ts us + 1) ts) (signedFit (wide ts us + 1) us)) (a + b) := by
  have p := h.bounds (wide_left ts us); have q := k.bounds (wide_right ts us)
  obtain ⟨x, x'⟩ := h.fit (wide ts us + 1) (Nat.le_succ_of_le (wide_left ts us))
  obtain ⟨y, y'⟩ := k.fit (wide ts us + 1) (Nat.le_succ_of_le (wide_right ts us))
  refine .ofWord (x.add y) (small _ (by rw [BitVec.toInt_add, x', y']) ?_ ?_) <;> rw [Nat.pow_succ] <;> omega

theorem Signed.sub (h : Signed e ts a) (k : Signed e us b) :
    Signed e (addL (leaf true) (signedFit (wide ts us + 1) ts) (notL (signedFit (wide ts us + 1) us))) (a - b) := by
  have p := h.bounds (wide_left ts us); have q := k.bounds (wide_right ts us)
  obtain ⟨x, x'⟩ := h.fit (wide ts us + 1) (Nat.le_succ_of_le (wide_left ts us))
  obtain ⟨y, y'⟩ := k.fit (wide ts us + 1) (Nat.le_succ_of_le (wide_right ts us))
  refine .ofWord (x.sub y) (small _ (by rw [BitVec.toInt_sub, x', y']) ?_ ?_) <;> rw [Nat.pow_succ] <;> omega

theorem Signed.neg (h : Signed e ts a) :
    Signed e (addL (leaf true) (signedFit (wide (litL 1 0) ts + 1) (litL 1 0)) (notL (signedFit (wide (litL 1 0) ts + 1) ts))) (-a) := by
  have := (Signed.lit (e := e) 0 1 0 (by decide)).sub h
  rwa [Int.zero_sub] at this

theorem Signed.less (h : Signed e ts a) (k : Signed e us b) :
    Holds e (join xor (join (fun a b => a == b) (signOf (signedFit (wide ts us) ts)) (signOf (signedFit (wide ts us) us)))
      (carryL (leaf true) (signedFit (wide ts us) ts) (notL (signedFit (wide ts us) us)))) (a < b) := by
  obtain ⟨x, x'⟩ := h.fit _ (wide_left ts us); obtain ⟨y, y'⟩ := k.fit _ (wide_right ts us)
  unfold Holds
  rw [eval_join, eval_join, x.sign, y.sign, (x.adder y.not true).1, ← BitVec.slt_eq_not_carry, BitVec.slt_iff_toInt_lt, x', y']

theorem Signed.ite [Decidable p] (c : Holds e t p) (h : Signed e ts a) (k : Signed e us b) :
    Signed e (iteL t (signedFit (wide ts us) ts) (signedFit (wide ts us) us)) (if p then a else b) := by
  obtain ⟨x, x'⟩ := h.fit _ (wide_left ts us); obtain ⟨y, y'⟩ := k.fit _ (wide_right ts us)
  refine .ofWord (Word.ite c x y) ?_
  split <;> assumption

/-! Conditions -/

def equalL : List Tree → List Tree → Tree
  | t :: ts, u :: us => join Bool.and (join (fun a b => a == b) t u) (equalL ts us)
  | _, _ => leaf true

/-- Whether `es` are the results of `equalL` from each bit on. -/
def equalTo : List Tree → List Tree → List Tree → Bool
  | t :: ts, u :: us, e :: es =>
    same e (join Bool.and (join (fun a b => a == b) t u) (es.headD (leaf true))) && equalTo ts us es
  | [], [], [] => true
  | _, _, _ => false

theorem equalTo_eq : ∀ {ts us es : List Tree}, equalTo ts us es = true → equalL ts us = es.headD (leaf true)
  | t :: ts, u :: us, e :: es, h => by
    simp only [equalTo, Bool.and_eq_true] at h
    rw [equalL, equalTo_eq h.2, List.headD_cons, same_eq h.1]
  | [], [], [], _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [equalTo] at h
  | [], [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [equalTo] at h

theorem eval_equalL : ∀ {ts us : List Tree}, ts.length = us.length →
    ((equalL ts us).eval e = true ↔ ∀ i, i < ts.length → bit e ts i = bit e us i)
  | [], [], _ => by simp [equalL, eval]
  | t :: ts, u :: us, h => by
    rw [equalL, eval_join, eval_join, Bool.and_eq_true, eval_equalL (by simpa using h), beq_iff_eq]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => rw [bit_succ, bit_succ]; exact h i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => by have := h (i + 1) (by simpa using hi); rwa [bit_succ, bit_succ] at this⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem Word.equal (h : Word e ts x) (k : Word e us y) : Holds e (equalL ts us) (x = y) := by
  unfold Holds
  rw [eval_equalL (h.1.trans k.1.symm)]
  constructor
  · intro r; exact BitVec.eq_of_getLsbD_eq fun i hi => by rw [← h.all, ← k.all]; exact r i (h.1 ▸ hi)
  · intro r i _; rw [h.all, k.all, r]

theorem Word.less (h : Word e ts x) (k : Word e us y) : Holds e (Tree.map Bool.not (carryL (leaf true) ts (notL us))) (x < y) := by
  unfold Holds
  rw [eval_map, (h.adder k.not true).1, ← BitVec.ult_eq_not_carry, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.lt_def]

theorem Number.equal (h : Number e ts n) (k : Number e us m) :
    Holds e (equalL (RuleBits.fit (leaf false) (wide ts us) ts) (RuleBits.fit (leaf false) (wide ts us) us)) (n = m) := by
  obtain ⟨a, a'⟩ := h.fit _ (wide_left ts us); obtain ⟨b, b'⟩ := k.fit _ (wide_right ts us)
  refine (a.equal b).trans ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← a', ← b', h]

theorem Signed.equal (h : Signed e ts a) (k : Signed e us b) :
    Holds e (equalL (signedFit (wide ts us) ts) (signedFit (wide ts us) us)) (a = b) := by
  obtain ⟨x, x'⟩ := h.fit _ (wide_left ts us); obtain ⟨y, y'⟩ := k.fit _ (wide_right ts us)
  refine (x.equal y).trans ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← x', ← y', h]

theorem Holds.const (b : Bool) (h : p ↔ b = true) : Holds e (leaf b) p := h.symm
theorem Holds.not (h : Holds e t p) : Holds e (Tree.map Bool.not t) (¬ p) := by
  unfold Holds at *; rw [eval_map, ← h]; cases t.eval e <;> simp
theorem Holds.and (h : Holds e t p) (k : Holds e u q) : Holds e (join Bool.and t u) (p ∧ q) := by
  unfold Holds at *; rw [eval_join, ← h, ← k, Bool.and_eq_true]
theorem Holds.or (h : Holds e t p) (k : Holds e u q) : Holds e (join Bool.or t u) (p ∨ q) := by
  unfold Holds at *; rw [eval_join, ← h, ← k, Bool.or_eq_true]
theorem Holds.imp (h : Holds e t p) (k : Holds e u q) : Holds e (join (fun a b => !a || b) t u) (p → q) := by
  unfold Holds at *; rw [eval_join, ← h, ← k]; cases t.eval e <;> cases u.eval e <;> simp
theorem Holds.iff (h : Holds e t p) (k : Holds e u q) : Holds e (join (fun a b => a == b) t u) (p ↔ q) := by
  unfold Holds at *; rw [eval_join, ← h, ← k]; cases t.eval e <;> cases u.eval e <;> simp
/-- An `if` between conditions or Booleans. -/
theorem Holds.ite [Decidable p] {q r : Prop} {v : Tree} (c : Holds e t p) (h : Holds e u q) (k : Holds e v r) :
    Holds e (Tree.pick t u v) (if p then q else r) := by
  unfold Holds at *; rw [eval_pick]
  by_cases hp : p
  · simp [c.2 hp, hp, h]
  · have : t.eval e = false := Bool.eq_false_iff.2 fun g => hp (c.1 g)
    simp [this, hp, k]
theorem Holds.iteBool [Decidable p] {c d : Bool} {v : Tree} (g : Holds e t p) (h : Holds e u (c = true)) (k : Holds e v (d = true)) :
    Holds e (Tree.pick t u v) ((if p then c else d) = true) := by
  have := Holds.ite g h k
  by_cases hp : p <;> simpa [hp] using this
theorem Holds.of (h : Holds e t p) (k : q ↔ p) : Holds e t q := h.trans k.symm
theorem Holds.input (fs : List (Nat → Bool)) (b : Bool) {j : Nat} (h : fs[j]? = some (fun _ => b)) :
    Holds (inputs fs) (node j (leaf true) (leaf false)) (b = true) := by
  have := inputs_at fs h 0
  rw [Nat.zero_mul, Nat.zero_add] at this
  simp [Holds, eval, this]

theorem not_true_iff (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> simp
theorem bang_true_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
theorem and_true_iff (b c : Bool) : (b && c) = true ↔ b = true ∧ c = true := by simp
theorem or_true_iff (b c : Bool) : (b || c) = true ↔ b = true ∨ c = true := by simp

theorem Holds.done (h : Holds e (leaf true) p) : p := h.1 rfl
end

/-! ### Search -/

namespace Search
open Lean Meta Elab Tactic RuleArithmetic

/-- How many different trees the search makes before it gives up. -/
def treeLimit : Nat := 20000

/-- A tree is a number here, and equal trees have equal numbers. Many branches
are the same tree, so this keeps the search small. The kernel also computes
each tree once, because it remembers what it has seen. -/
abbrev Id := Nat

/-- A Boolean function of two inputs, as a mask of the four cases. -/
abbrev Table := Nat

def table (f : Bool → Bool → Bool) : Table :=
  (f false false).toNat + 2 * (f false true).toNat + 4 * (f true false).toNat + 8 * (f true true).toNat

structure Store where
  /-- The input that each tree asks for, and its branches. The first two trees
  are the constants. -/
  nodes : Array (Nat × Id × Id) := #[(0, 0, 0), (0, 1, 1)]
  terms : Array Expr := #[mkApp (mkConst ``Tree.leaf) (toExpr false), mkApp (mkConst ``Tree.leaf) (toExpr true)]
  known : Std.HashMap (Nat × Id × Id) Id := {}
  joined : Std.HashMap (Table × Id × Id) Id := {}

structure Context where
  /-- The function of each input, once they are all known. -/
  inputs : Array Expr
  /-- What the trees stand for: `inputs fs`. -/
  env : Expr
  /-- The numbers in the distance of a shift. -/
  early : Array Expr

structure Found where
  /-- The inputs, each with its width and the facts that a proof about it needs. -/
  inputs : Array (Expr × Nat × Array Expr) := #[]
  cache : Std.HashMap Expr (List Id × Expr) := {}
  store : Store := {}
  /-- The sums and carries of the latest addition. -/
  added : List Id × List Id := ([], [])
  /-- The steps of the latest comparison. -/
  compared : List Id := []
  /-- The steps of the latest shift by an unknown distance. -/
  shifts : List (List Id) := []
  early : Array Expr := #[]
  /-- Whether the search is in the distance of a shift. -/
  distance : Bool := false

/-- Without a context, the search only collects the inputs. -/
abbrev M := ReaderT (Option Context) (StateRefT Found TacticM)

def leafId (b : Bool) : Id := b.toNat

def node (v : Nat) (h l : Id) : M Id := do
  if h == l then return h
  let s := (← get).store
  if let some t := s.known[(v, h, l)]? then return t
  let t := s.nodes.size
  if t ≥ treeLimit then throwError "too many cases"
  let e := mkApp3 (mkConst ``Tree.node) (mkRawNatLit v) s.terms[h]! s.terms[l]!
  modify fun f => { f with store.nodes := f.store.nodes.push (v, h, l), store.terms := f.store.terms.push e,
                           store.known := f.store.known.insert (v, h, l) t }
  return t

partial def joinIds (f : Table) (t u : Id) : M Id := do
  if t < 2 && u < 2 then return (f >>> (2 * t + u)) % 2
  if let some r := (← get).store.joined[(f, t, u)]? then return r
  let nodes := (← get).store.nodes
  let ((v, th, tl), (w, uh, ul)) := (nodes[t]!, nodes[u]!)
  let r ← if u < 2 || t ≥ 2 && w < v then node v (← joinIds f th u) (← joinIds f tl u)
    else if t < 2 || v < w then node w (← joinIds f t uh) (← joinIds f t ul)
    else node v (← joinIds f th uh) (← joinIds f tl ul)
  modify fun s => { s with store.joined := s.store.joined.insert (f, t, u) r }
  return r

def join (f : Bool → Bool → Bool) (t u : Id) : M Id := joinIds (table f) t u
def notId (t : Id) : M Id := join (fun a _ => !a) t 0
def pick (c t u : Id) : M Id := do join or (← join and c t) (← join (fun a b => !a && b) c u)
def most (t u c : Id) : M Id := do join or (← join and t u) (← join and c (← join or t u))

def treeExpr (t : Id) : M Expr := return (← get).store.terms[t]!

def listExpr (ts : List Id) : M Expr := do
  let terms := (← get).store.terms
  return ts.foldr (fun t e => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Tree) terms[t]! e)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Tree))

/-! The functions on lists, for these numbers. -/

def fit (pad : Id) (n : Nat) (ts : List Id) : List Id := ts.take n ++ List.replicate (n - ts.length) pad
def shiftL (k : Nat) (ts : List Id) : List Id := List.replicate k 0 ++ ts
def signOf (ts : List Id) : Id := ts.getLastD 0
def signedFit (n : Nat) (ts : List Id) : List Id := fit (signOf ts) n ts
def litL (w n : Nat) : List Id := (List.range w).map fun i => leafId (n.testBit i)
def zipL (f : Bool → Bool → Bool) (ts us : List Id) : M (List Id) := (ts.zip us).mapM fun (t, u) => join f t u
def notL (ts : List Id) : M (List Id) := ts.mapM notId
def iteL (c : Id) (ts us : List Id) : M (List Id) := (ts.zip us).mapM fun (t, u) => pick c t u
def varL (c j w start : Nat) : M (List Id) := (List.range w).mapM fun i => node ((start + i) * c + j) 1 0

def shiftsL (left : Bool) (ts ks : List Id) : M (List Id) := do
  let mut (s, ts) := (1, ts)
  let mut steps := #[]
  for k in ks do
    ts ← iteL k (fit 0 ts.length (if left then shiftL (min s ts.length) ts else ts.drop s)) ts
    steps := steps.push ts
    s := 2 * s
  modify fun f => { f with shifts := steps.toList }
  return ts

/-- Apply a theorem that ends in a statement about `target`. -/
def conclude (thm : Name) (args : Array Expr) (target : Expr) : MetaM Expr := do
  let f ← mkConstWithFreshMVarLevels thm
  let (xs, bis, type) ← forallMetaTelescope (← inferType f)
  let explicit := (xs.zip bis).filterMap fun (x, bi) => if bi.isExplicit then some x else none
  unless ← isDefEq type.appArg! target do throwError "{thm} does not fit"
  unless explicit.size == args.size do throwError "{thm} needs other arguments"
  for (x, a) in explicit.zip args do
    unless ← isDefEq x a do throwError "{thm} has another argument"
  instantiateMVars (mkAppN f xs)

/-- Keep the computed trees, and let the kernel compare them with the ones in
the theorem. -/
def keep (thm : Name) (args : Array Expr) (target : Expr) (ts : Unit → M (List Id)) (single := false) : M (List Id × Expr) := do
  if (← read).isNone then return ([], target)
  let ts ← ts ()
  let mut h ← conclude thm args target
  let mut type ← instantiateMVars (← inferType h)
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- Replace each chain of steps by its results.
  for (op, lemm) in [(``addL, ``addsTo_sum), (``carryL, ``addsTo_carry), (``equalL, ``equalTo_eq), (``RuleBits.shiftsL, ``shiftsTo_eq)] do
    if let some old := type.find? (·.isAppOf op) then
      let args := old.getAppArgs
      let found := (← get)
      let (results, new) ← if op == ``equalL then
          let es ← listExpr found.compared
          pure (#[es], mkApp3 (mkConst ``List.headD [.zero]) (mkConst ``Tree) es (← treeExpr 1))
        else if op == ``RuleBits.shiftsL then
          let lists := mkApp (mkConst ``List [0]) (mkConst ``Tree)
          let rs := (← found.shifts.mapM fun ts => listExpr ts).foldr (mkApp3 (mkConst ``List.cons [.zero]) lists) (mkApp (mkConst ``List.nil [.zero]) lists)
          pure (#[rs], mkApp3 (mkConst ``List.getLastD [.zero]) lists rs args[3]!)
        else
          let (os, ds) := (← listExpr found.added.1, ← listExpr found.added.2)
          pure (#[os, ds], if op == ``addL then os else mkApp3 (mkConst ``List.getLastD [.zero]) (mkConst ``Tree) ds args[0]!)
      let eq := mkAppN (mkConst lemm) (args ++ results ++ #[yes])
      let kind ← inferType old
      let motive := .lam `l kind (type.replace fun e => if e == old then some (.bvar 0) else none) .default
      h := mkApp6 (mkConst ``Eq.ndrec [.zero, 1]) kind old motive h new eq
      type := motive.bindingBody!.instantiate1 new
  -- Every relation has the arguments e, trees, ..., subject.
  let e := type.getArg! 0
  let old := type.getArg! 1
  let new ← if single then treeExpr (ts.headD 0) else listExpr ts
  let out := match type.getAppFn.constName? with
    | some ``Word => mkAppN (mkConst ``Word.cast) #[e, old, new, type.getArg! 2, type.getArg! 3, h, yes]
    | some ``Number => mkAppN (mkConst ``Number.cast) #[e, old, new, type.getArg! 2, h, yes]
    | some ``Signed => mkAppN (mkConst ``Signed.cast) #[e, old, new, type.getArg! 2, h, yes]
    | _ => mkAppN (mkConst ``Holds.cast) #[e, old, new, type.getArg! 2, h, yes]
  return (ts, out)

/-- `addL` and `carryL`. -/
def adder (c : Id) (ts us : List Id) : M (List Id × Id) := do
  let mut c := c
  let mut out := #[]
  let mut carries := #[]
  for (t, u) in ts.zip us do
    out := out.push (← join xor t (← join xor u c))
    c ← most t u c
    carries := carries.push c
  modify fun s => { s with added := (out.toList, carries.toList) }
  return (out.toList, c)

def equal (ts us : List Id) : M Id := do
  let mut out := 1
  let mut steps := []
  for (t, u) in (ts.zip us).reverse do
    out ← join and (← join (fun a b => a == b) t u) out
    steps := out :: steps
  modify fun s => { s with compared := steps }
  return out

def wide (ts us : List Id) : Nat := max ts.length us.length
def pad (ts us : List Id) (more := 0) : List Id × List Id := (fit 0 (wide ts us + more) ts, fit 0 (wide ts us + more) us)
def signedPad (ts us : List Id) (more := 0) : List Id × List Id := (signedFit (wide ts us + more) ts, signedFit (wide ts us + more) us)

/-- The value of a number that mentions no input. -/
def closed? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.nat? then return some n
  if e.hasFVar || e.hasMVar then return none
  return (← whnfD e).rawNatLit? <|> (← evalNat e |>.run)

def power? (e : Expr) : MetaM (Option Nat) := do
  let some n ← closed? e | return none
  return if n == 2 ^ n.log2 then some n.log2 else none

def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- A term that the trees do not look into. `thm` says that its bits are inputs. -/
def input (thm : Name) (x f : Expr) (width : Nat) (facts : Array Expr) : M (List Id × Expr) := do
  let some ctx ← read
    | do
      unless (← get).inputs.any (·.1 == f) do modify fun s => { s with inputs := s.inputs.push (f, width, facts) }
      return ([], x)
  let some j := ctx.inputs.findIdx? (· == f) | throwError "unknown input"
  let c := ctx.inputs.size
  let fs := ctx.env.appArg!
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkNatLit c)) (← mkEq (← mkAppM ``List.length #[fs]) (mkNatLit c))
  let some_ ← mkAppM ``some #[f]
  let hj ← mkExpectedTypeHint (← mkEqRefl some_) (← mkEq (← mkAppM ``getElem? #[fs, mkNatLit j]) some_)
  if thm == ``Holds.input then
    return ([← node j 1 0], ← mkAppOptM thm #[fs, x, mkNatLit j, hj])
  let h ← match thm with
    | ``Word.input => mkAppM thm #[fs, x, hc, hj]
    | _ => mkAppM thm (#[fs, x, hc, hj] ++ facts)
  let ts ← varL c j width (if thm == ``Number.inputEarly then early else 0)
  -- The literals of the theorem compute to these trees.
  let type ← instantiateMVars (← inferType h)
  let (e, old, new) := (type.getArg! 0, type.getArg! 1, ← listExpr ts)
  let h := match type.getAppFn.constName? with
    | some ``Word => mkAppN (mkConst ``Word.cast) #[e, old, new, type.getArg! 2, type.getArg! 3, h, yes]
    | some ``Number => mkAppN (mkConst ``Number.cast) #[e, old, new, type.getArg! 2, h, yes]
    | _ => mkAppN (mkConst ``Signed.cast) #[e, old, new, type.getArg! 2, h, yes]
  return (ts, h)

/-- The narrowest width for which `fits` finds a proof. -/
def width? (lo : Nat) (fits : Nat → TacticM (Option (Array Expr))) : TacticM (Option (Nat × Array Expr)) := do
  let mut (lo, hi) := (lo, 65)
  let mut best := none
  while lo < hi do
    let mid := if best.isNone then 64 else (lo + hi) / 2
    match ← fits mid with
    | some h => best := some (mid, h); hi := mid
    | none => if best.isNone then return none else lo := mid + 1
  return best

def earlyBits (n : Expr) : MetaM Expr := do
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``Nat.testBit #[n, ← mkAppM ``HSub.hSub #[i, mkConst ``early]])

mutual

partial def cached (e : Expr) (find : M (List Id × Expr)) : M (List Id × Expr) := do
  if (← read).isSome then if let some r := (← get).cache[e]? then return r
  let r ← find
  if (← read).isSome then modify fun s => { s with cache := s.cache.insert e r }
  return r

partial def number (n : Expr) : M (List Id × Expr) := cached n do
  let env := (← read).map (·.env)
  if let some k ← closed? n then
    let w := k.log2 + 1
    let some env := env | return ([], n)
    let h := mkAppN (mkConst ``Number.lit) #[env, mkNatLit k, mkNatLit w, yes]
    let new ← listExpr (litL w k)
    let old := mkApp2 (mkConst ``RuleBits.litL) (mkNatLit w) (mkNatLit k)
    return (litL w k, mkAppN (mkConst ``Number.cast) #[env, old, new, n, h, yes])
  let both (thm : Name) (a b : Expr) (op : List Id → List Id → M (List Id)) := do
    let (ts, h) ← number a
    let (us, k) ← number b
    keep thm #[h, k] n fun _ => op ts us
  let shift (thm : Name) (a : Expr) (k : Nat) (op : List Id → List Id) (power := false) := do
    let (ts, h) ← number a
    keep thm (if power then #[h, mkNatLit k, yes] else #[h, mkNatLit k]) n fun _ => return op ts
  match n.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => both ``Number.and a b fun ts us => let (ts, us) := pad ts us; (zipL and ts us)
  | (``HOr.hOr, #[_, _, _, _, a, b]) => both ``Number.or a b fun ts us => let (ts, us) := pad ts us; (zipL or ts us)
  | (``HXor.hXor, #[_, _, _, _, a, b]) => both ``Number.xor a b fun ts us => let (ts, us) := pad ts us; (zipL xor ts us)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => both ``Number.add a b fun ts us => do let (ts, us) := pad ts us 1; return (← adder 0 ts us).1
  | (``HSub.hSub, #[_, _, _, _, a, b]) => both ``Number.sub a b fun ts us => do
      let (ts, us) := pad ts us
      let (out, c) ← adder 1 ts (← notL us)
      iteL (← notId c) (litL ts.length 0) out
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
    let some k ← closed? k
      | let (ts, h) ← number a
        let (us, g) ← distance k
        return ← keep ``Number.shrBy #[h, g] n fun _ => shiftsL false ts us
    shift ``Number.shr a k (·.drop k)
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) =>
    let some k ← closed? k | throwError "unknown shift"
    if k > 128 then throwError "long shift"
    shift ``Number.shl a k (shiftL k)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some k ← power? b then shift ``Number.mul a k (shiftL k) true
    else if let some k ← power? a then shift ``Number.mul' b k (shiftL k) true
    else unknown
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    let some k ← power? b | unknown
    shift ``Number.div a k (·.drop k) true
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some k ← power? b | unknown
    shift ``Number.mod a k (fit 0 k) true
  | (``BitVec.toNat, #[_, x]) =>
    let (ts, h) ← word x
    keep ``Word.number #[h] n fun _ => return ts
  | (``Min.min, #[_, _, a, b]) =>
    let same ← mkAppM ``Nat.min_def #[]
    let some (_, _, choice) := (← instantiateForall (← inferType same) #[a, b]).eq? | throwError "unknown minimum"
    let (ts, h) ← number choice
    let some env := env | return (ts, h)
    return (ts, mkAppN (mkConst ``Number.min) #[env, ← listExpr ts, a, b, h])
  | (``Int.toNat, #[z]) =>
    let (``BitVec.toInt, #[w, x]) := z.getAppFnArgs | unknown
    let some k := w.nat? | unknown
    let small ← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[x], ← twoPow (k - 1)]
    let (ts, h) ← number (← mkAppM ``ite #[small, ← mkAppM ``BitVec.toNat #[x], mkNatLit 0])
    if env.isNone then return (ts, h)
    return (ts, ← mkAppM ``Number.index #[h])
  | (``ite, #[_, p, _, a, b]) =>
    let (t, c) ← holds p
    let (ts, h) ← number a
    let (us, k) ← number b
    keep ``Number.ite #[c, h, k] n fun _ => let (ts, us) := pad ts us; (iteL (t.headD 0) ts us)
  | _ => unknown
where unknown : M (List Id × Expr) := do
  if (← get).distance then modify fun s => { s with early := s.early.push n }
  let first := match ← read with
    | some ctx => ctx.early.contains n
    | none => false
  let thm := if first then ``Number.inputEarly else ``Number.input
  let f ← if first then earlyBits n else pure (mkApp (mkConst ``Nat.testBit) n)
  let (v, facts) ← match (← get).inputs.find? (·.1 == f) with
    | some (_, v, facts) => pure (v, facts)
    | none =>
      let some r ← width? 0 fun k => do
          let some h ← linear? (← mkAppM ``LT.lt #[n, mkNatLit (2 ^ k)]) | return none
          return some #[← mkExpectedTypeHint h (← mkAppM ``LT.lt #[n, ← twoPow k])]
        | throwError "no bound for {n}"
      pure r
  input thm n f v facts

/-- The number of bits in a shift. -/
partial def distance (n : Expr) : M (List Id × Expr) := do
  let old := (← get).distance
  modify fun s => { s with distance := true }
  let r ← number n
  modify fun s => { s with distance := old }
  return r

partial def word (x : Expr) : M (List Id × Expr) := cached x do
  let some w := (← whnfR (← inferType x)).appArg!.nat? | throwError "unknown width"
  let env := (← read).map (·.env)
  if !x.hasFVar then
    if let some ⟨_, v⟩ ← getBitVecValue? x then
      let some env := env | return ([], x)
      let h := mkAppN (mkConst ``Word.lit) #[env, mkNatLit w, mkNatLit v.toNat]
      let h ← mkExpectedTypeHint h (mkAppN (mkConst ``Word) #[env, mkApp2 (mkConst ``RuleBits.litL) (mkNatLit w) (mkNatLit v.toNat), mkNatLit w, x])
      let old := mkApp2 (mkConst ``RuleBits.litL) (mkNatLit w) (mkNatLit v.toNat)
      return (litL w v.toNat, mkAppN (mkConst ``Word.cast) #[env, old, ← listExpr (litL w v.toNat), mkNatLit w, x, h, yes])
  let both (thm : Name) (a b : Expr) (op : List Id → List Id → M (List Id)) := do
    let (ts, h) ← word a
    let (us, k) ← word b
    keep thm #[h, k] x fun _ => op ts us
  let one (thm : Name) (a : Expr) (more : Array Expr) (op : List Id → M (List Id)) := do
    let (ts, h) ← word a
    keep thm (#[h] ++ more) x fun _ => op ts
  match x.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => both ``Word.and a b fun ts us => (zipL and ts us)
  | (``HOr.hOr, #[_, _, _, _, a, b]) => both ``Word.or a b fun ts us => (zipL or ts us)
  | (``HXor.hXor, #[_, _, _, _, a, b]) => both ``Word.xor a b fun ts us => (zipL xor ts us)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => both ``Word.add a b fun ts us => return (← adder 0 ts us).1
  | (``HSub.hSub, #[_, _, _, _, a, b]) => both ``Word.sub a b fun ts us => return (← adder 1 ts (← notL us)).1
  | (``Neg.neg, #[_, _, a]) => one ``Word.neg a #[] fun ts => return (← adder 1 (litL w 0) (← notL ts)).1
  | (``Complement.complement, #[_, _, a]) => one ``Word.not a #[] fun ts => notL ts
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) =>
    let some n ← closed? k
      | let (ts, h) ← word a
        let (us, g) ← distance k
        return ← keep ``Word.shlBy #[h, g] x fun _ => shiftsL true ts us
    if n > 128 then throwError "long shift"
    one ``Word.shl a #[k] fun ts => return fit 0 w (shiftL n ts)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
    let some n ← closed? k
      | let (ts, h) ← word a
        let (us, g) ← distance k
        return ← keep ``Word.shrBy #[h, g] x fun _ => shiftsL false ts us
    one ``Word.shr a #[k] fun ts => return fit 0 w (ts.drop n)
  | (``BitVec.sshiftRight, #[_, a, k]) =>
    let z ← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``BitVec.toInt #[a], k]
    let same := mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit w) z
    let (ts, h) ← word same
    let some env := env | return (ts, h)
    return (ts, ← mkExpectedTypeHint h (mkAppN (mkConst ``Word) #[env, ← listExpr ts, mkNatLit w, x]))
  | (``BitVec.setWidth, #[_, _, a]) => one ``Word.setWidth a #[mkNatLit w] fun ts => return fit 0 w ts
  | (``BitVec.signExtend, #[_, _, a]) => one ``Word.signExtend a #[mkNatLit w] fun ts => return signedFit w ts
  | (``BitVec.ofNat, #[_, n]) =>
    let (ts, h) ← number n
    keep ``Number.word #[h, mkNatLit w] x fun _ => return fit 0 w ts
  | (``BitVec.ofInt, #[_, z]) =>
    let (ts, h) ← signed z
    keep ``Signed.word #[h, mkNatLit w] x fun _ => return signedFit w ts
  | (``ite, #[_, p, _, a, b]) =>
    let (t, c) ← holds p
    let (ts, h) ← word a
    let (us, k) ← word b
    keep ``Word.ite #[c, h, k] x fun _ => (iteL (t.headD 0) ts us)
  | _ => input ``Word.input x (← mkAppM ``BitVec.getLsbD #[x]) w #[]

partial def signed (z : Expr) : M (List Id × Expr) := cached z do
  let env := (← read).map (·.env)
  if let some k := z.int? then
    let w := k.natAbs.log2 + 2
    let some env := env | return ([], z)
    let n := (k % 2 ^ w).toNat
    let x ← mkAppM ``BitVec.toInt #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)]
    let e ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Int) z) (← mkEq x z)
    let h := mkAppN (mkConst ``Signed.lit) #[env, z, mkNatLit w, mkNatLit n, e]
    let old := mkApp2 (mkConst ``RuleBits.litL) (mkNatLit w) (mkNatLit n)
    return (litL w n, mkAppN (mkConst ``Signed.cast) #[env, old, ← listExpr (litL w n), z, h, yes])
  let both (thm : Name) (a b : Expr) (op : List Id → List Id → M (List Id)) := do
    let (ts, h) ← signed a
    let (us, k) ← signed b
    keep thm #[h, k] z fun _ => op ts us
  match z.getAppFnArgs with
  | (``BitVec.toInt, #[_, x]) =>
    let (ts, h) ← word x
    keep ``Word.signed #[h] z fun _ => return ts
  | (``Nat.cast, #[_, _, n]) | (``Int.ofNat, #[n]) =>
    let (ts, h) ← number n
    keep ``Number.signed #[h] z fun _ => return fit 0 (ts.length + 1) ts
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => both ``Signed.add a b fun ts us => do let (ts, us) := signedPad ts us 1; return (← adder 0 ts us).1
  | (``HSub.hSub, #[_, _, _, _, a, b]) => both ``Signed.sub a b fun ts us => do let (ts, us) := signedPad ts us 1; return (← adder 1 ts (← notL us)).1
  | (``Neg.neg, #[_, _, a]) =>
    let (ts, h) ← signed a
    keep ``Signed.neg #[h] z fun _ => do let (zero, ts) := signedPad (litL 1 0) ts 1; return (← adder 1 zero (← notL ts)).1
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
    let some n ← closed? k | throwError "unknown shift"
    let (ts, h) ← signed a
    keep ``Signed.shr #[h, k] z fun _ => return signedFit ts.length (ts.drop n ++ [signOf ts])
  | (``ite, #[_, p, _, a, b]) =>
    let (t, c) ← holds p
    let (ts, h) ← signed a
    let (us, k) ← signed b
    keep ``Signed.ite #[c, h, k] z fun _ => let (ts, us) := signedPad ts us; (iteL (t.headD 0) ts us)
  | _ => do
    let old := (← get).inputs.find? fun (f, _) => f.isAppOfArity ``BitVec.getLsbD 2 && f.appArg!.isAppOfArity ``BitVec.ofInt 2 && f.appArg!.appArg! == z
    let (v, facts) ← match old with
      | some (_, v, facts) => pure (v, facts)
      | none =>
        let some r ← width? 1 fun k => do
            let some lo ← linear? (← mkAppM ``LE.le #[toExpr (-(2 ^ (k - 1)) : Int), z]) | return none
            let some hi ← linear? (← mkAppM ``LT.lt #[z, toExpr ((2 ^ (k - 1)) : Int)]) | return none
            return some #[← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit k]), lo, hi]
          | throwError "no bound for {z}"
        pure r
    input ``Signed.input z (← mkAppM ``BitVec.getLsbD #[mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit v) z]) v facts

/-- A condition has one tree. -/
partial def holds (p : Expr) : M (List Id × Expr) := cached p do
  let env := (← read).map (·.env)
  let constant (b : Bool) := do
    let some env := env | return ([], p)
    let q ← mkEq (toExpr b) (mkConst ``Bool.true)
    let h ← if b then mkAppM ``iff_of_true #[← mkDecideProof p, ← mkEqRefl (mkConst ``Bool.true)]
      else mkAppM ``iff_of_false #[← mkDecideProof (mkNot p), ← mkDecideProof (mkNot q)]
    return ([leafId b], mkAppN (mkConst ``Holds.const) #[env, p, toExpr b, h])
  let both (thm : Name) (kind : Expr → M (List Id × Expr)) (a b : Expr) (op : List Id → List Id → M Id) (target := p) := do
    let (ts, h) ← kind a
    let (us, k) ← kind b
    keep thm #[h, k] target (fun _ => return [← op ts us]) true
  let connect (thm : Name) (a b : Expr) (f : Bool → Bool → Bool) :=
    both thm holds a b fun ts us => join f (ts.headD 0) (us.headD 0)
  let negate (q : Expr) (target := p) := do
    let (ts, h) ← holds q
    keep ``Holds.not #[h] target (fun _ => return [← notId (ts.headD 0)]) true
  let rewrite (iff : Expr) : M (List Id × Expr) := do
    let q := (← inferType iff).appArg!
    let (ts, h) ← holds q
    if env.isNone then return (ts, h)
    return (ts, ← mkAppM ``Holds.of #[h, iff])
  let less (a b target : Expr) : M (List Id × Expr) := do
    let type ← whnfR (← inferType a)
    let compare (ts us : List Id) : M Id := do notId (← adder 1 ts (← notL us)).2
    if type.isConstOf ``Nat then both ``Number.less number a b (fun ts us => let (ts, us) := pad ts us; compare ts us) target
    else if type.isConstOf ``Int then
      both ``Signed.less signed a b (fun ts us => do
        let (ts, us) := signedPad ts us
        let (_, c) ← adder 1 ts (← notL us)
        join xor (← join (fun a b => a == b) (signOf ts) (signOf us)) c) target
    else if type.isAppOf ``BitVec then both ``Word.less word a b compare target
    else throwError "unknown order"
  match p.getAppFnArgs with
  | (``True, _) => constant true
  | (``False, _) => constant false
  | (``Not, #[a]) => negate a
  | (``Ne, #[_, a, b]) => negate (← mkEq a b)
  | (``And, #[a, b]) => connect ``Holds.and a b Bool.and
  | (``Or, #[a, b]) => connect ``Holds.or a b Bool.or
  | (``Iff, #[a, b]) => connect ``Holds.iff a b fun a b => a == b
  | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) => less a b p
  | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) =>
    let type ← whnfR (← inferType a)
    let thm := if type.isConstOf ``Nat then ``Nat.not_lt else if type.isConstOf ``Int then ``Int.not_lt else ``BitVec.not_lt
    rewrite (← mkAppM ``Iff.symm #[← conclude thm #[] (← mkAppM ``LE.le #[a, b])])
  | (``ite, #[_, c, _, a, b]) => choose ``Holds.ite c a b
  | (``Eq, #[type, a, b]) =>
    let type ← whnfR type
    if type.isConstOf ``Nat then
      both ``Number.equal number a b fun ts us => let (ts, us) := pad ts us; equal ts us
    else if type.isConstOf ``Int then
      both ``Signed.equal signed a b fun ts us => let (ts, us) := signedPad ts us; equal ts us
    else if type.isAppOf ``BitVec then both ``Word.equal word a b equal
    else if !type.isConstOf ``Bool then throwError "unknown type"
    else if b.isConstOf ``Bool.false then rewrite (← mkAppM ``not_true_iff #[a])
    else if !b.isConstOf ``Bool.true then rewrite (← mkAppOptM ``Bool.eq_iff_iff #[a, b])
    else match a.getAppFnArgs with
      | (``Bool.true, _) => constant true
      | (``Bool.false, _) => constant false
      | (``Decidable.decide, #[q, i]) => rewrite (← mkAppOptM ``decide_eq_true_iff #[q, i])
      | (``and, #[x, y]) => rewrite (← mkAppM ``and_true_iff #[x, y])
      | (``or, #[x, y]) => rewrite (← mkAppM ``or_true_iff #[x, y])
      | (``not, #[x]) => rewrite (← mkAppM ``bang_true_iff #[x])
      | (``ite, #[_, c, _, x, y]) => choose ``Holds.iteBool c (← mkEq x b) (← mkEq y b)
      | _ =>
        if a.isAppOf ``ite || a.hasLooseBVars then throwError "unknown condition"
        input ``Holds.input a (.lam `i (mkConst ``Nat) a .default) 0 #[]
  | _ =>
    if let .forallE _ a b _ := p then
      if !b.hasLooseBVars && (← isProp a) then return ← connect ``Holds.imp a b fun a b => !a || b
    throwError "unknown condition"
where choose (thm : Name) (c a b : Expr) : M (List Id × Expr) := do
  let (t, g) ← holds c
  let (ts, h) ← holds a
  let (us, k) ← holds b
  keep thm #[g, h, k] p (fun _ => return [← pick (t.headD 0) (ts.headD 0) (us.headD 0)]) true

end

/-- Prove `p` by computing its tree. -/
def prove (p : Expr) : TacticM (Option Expr) := do
  let (_, found) ← (holds p).run none |>.run {}
  let inputs ← found.inputs.mapM fun (f, facts) => do
    if f.isAppOfArity ``Nat.testBit 1 && found.early.contains f.appArg! then return (← earlyBits f.appArg!, facts)
    return (f, facts)
  let found := { found with inputs }
  let fs := inputs.map (·.1)
  if fs.size > 8 then return none
  let bits ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
  let list ← mkListLit bits fs.toList
  let ((ts, h), _) ← (holds p).run (some { inputs := fs, env := mkApp (mkConst ``RuleBits.inputs) list, early := found.early }) |>.run { found with cache := {} }
  unless ts == [1] do return none
  return some (← mkAppM ``Holds.done #[h])

/-- Prove a goal about shifts, masks, sums and comparisons of whole numbers. -/
elab "bits" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if let some h ← prove target then return ← goal.assign h
  -- Add the hypotheses that it understands: first those that only mention what
  -- the goal is about, because each one makes the trees larger.
  let inputs (p : Expr) : TacticM (Option (Array Expr)) := do
    try return some ((← (holds p).run none |>.run {}).2.inputs.map (·.1)) catch _ => return none
  let about ← inputs target
  let mut known := #[]
  for d in (← getLCtx).decls.toArray.reduceOption do
    unless d.isImplementationDetail || !(← isProp d.type) do
      let t ← instantiateMVars d.type
      if let some fs ← inputs t then
        known := known.push (d.toExpr, t, (about.getD #[]).any (fs.contains ·) && fs.all ((about.getD #[]).contains ·))
  if known.isEmpty then throwError "the bits do not settle this"
  let implied (facts : Array (Expr × Expr × Bool)) : TacticM (Option Expr) := do
    let p ← facts.foldlM (init := target) fun p (_, t, _) => mkArrow t p
    return (← prove p).map (mkAppN · (facts.map (·.1)).reverse)
  let near := known.filter (·.2.2)
  if !near.isEmpty && near.size < known.size then
    if let some h ← (try implied near catch _ => pure none) then return ← goal.assign h
  let some h ← implied known | throwError "the bits do not settle this"
  goal.assign h

end Search

/-! ### Single bits

Code that keeps a set in the bits of a word tests and changes one bit, at a place
that is not a constant. Only that bit matters, so there is no need to follow the
other ones. -/

theorem shift_within (x : BitVec w) (n : Nat) : (if n < w then x <<< n else 0) = x <<< n := by
  split
  · rfl
  · rw [BitVec.shiftLeft_eq_zero (by omega)]; rfl

theorem get_one_bit (n m : Nat) : ((1 : BitVec w) <<< n).getLsbD m = decide (n = m ∧ m < w) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : n = m
  · subst h; by_cases k : n < w <;> simp [BitVec.getLsbD_one, k]; omega
  · by_cases k : m < w <;> by_cases l : m < n <;> simp [h, k, l] <;> omega

theorem test_bit (x : BitVec w) (n : Nat) : (x &&& (1 : BitVec w) <<< n) = 0 ↔ x.getLsbD n = false := by
  constructor
  · intro h
    by_cases k : n < w
    · have := congrArg (fun y => y.getLsbD n) h
      simpa [get_one_bit, k] using this
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro m _
    by_cases k : n = m
    · subst k; simp [h]
    · rw [BitVec.getLsbD_and, get_one_bit, decide_eq_false (fun e => k e.1), Bool.and_false]
      exact BitVec.getLsbD_zero.symm

theorem test_bit' (x : BitVec w) (n : Nat) : ((1 : BitVec w) <<< n &&& x) = 0 ↔ x.getLsbD n = false := by
  rw [BitVec.and_comm]; exact test_bit x n

theorem zero_bit (n : Nat) : (0 : BitVec w).getLsbD n = false := BitVec.getLsbD_zero

/-- An index that a shift made is not negative. -/
theorem toInt_shifted (x : BitVec w) (n : Nat) (h : 0 < n) : (x >>> n).toInt = ((x >>> n).toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos]
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have : 2 ≤ 2 ^ n := by have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this
  have := Nat.div_le_div_left this (show 0 < 2 by decide) (a := x.toNat)
  have := x.isLt
  omega

theorem length_le (x : BitVec w) (n : Nat) (h : n < 2 ^ w) : BitVec.ofInt w (n : Int) ≤ x ↔ n ≤ x.toNat := by
  rw [BitVec.ofInt_natCast, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem length_lt (x : BitVec w) (n : Nat) (h : n < 2 ^ w) : x < BitVec.ofInt w (n : Int) ↔ x.toNat < n := by
  rw [BitVec.ofInt_natCast, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A new list has the same value at every place. -/
theorem new_list {α : Type} (n i : Nat) (d : α) : ((List.replicate n d)[i]?).getD d = d := by
  rw [List.getElem?_replicate]; split <;> rfl

/-- Write each test of an index that a shift made in the same way. -/
syntax "plain_indexes" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| plain_indexes $[$l]?) => `(tactic| simp (disch := omega) only [BitVec.ofNat_toNat, BitVec.setWidth_eq, toInt_shifted,
  length_le, length_lt, Int.toNat_natCast, Int.ofNat_lt, Int.natCast_nonneg, true_and, and_true, gt_iff_lt, ge_iff_le, List.length_set, List.nil_append,
  new_list, List.length_replicate, Int.reduceToNat] $[$l]?)

/-- State what a rule says about single bits. -/
syntax "single_bits" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| single_bits $[$l]?) => `(tactic| simp only [shift_within, ne_eq, test_bit, test_bit', BitVec.getLsbD_or,
  BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, get_one_bit, zero_bit, Bool.false_or, Bool.false_and,
  Bool.and_false, Bool.or_false] $[$l]?)

/-! ### Undoing the steps of a hash

A step such as `x * 31`, `x ^ (x >> 33)` or `x + c` gives different results for
different x, as long as numbers wrap around at a power of two. So two equal
results of the same steps have equal inputs. Each lemma undoes one step. A
modulus of zero stands for numbers that do not wrap around. -/

theorem mix_start {a b : Nat} (h : a = b) : a % 0 = b % 0 := by simpa using h
theorem mix_end {a b : Nat} (h : a % 0 = b % 0) : a = b := by simpa using h

theorem mix_mod_same {m x y : Nat} (h : (x % m) % m = (y % m) % m) : x % m = y % m := by simpa using h
theorem mix_mod_zero {m x y : Nat} (h : (x % m) % 0 = (y % m) % 0) : x % m = y % m := by simpa using h
theorem mix_mod_small {m n x y : Nat} (d : m % n = 0) (h : (x % n) % m = (y % n) % m) : x % n = y % n := by
  have := congrArg (· % n) h
  simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero d)] using this
theorem mix_mod_large {m n x y : Nat} (d : n % m = 0) (h : (x % n) % m = (y % n) % m) : x % m = y % m := by
  simpa [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero d)] using h

theorem mix_add {m x y z : Nat} (h : (x + z) % m = (y + z) % m) : x % m = y % m := by
  have h' := congrArg (Nat.cast (R := Int)) h
  simp only [Int.natCast_emod, Int.natCast_add] at h'
  have := Int.emod_add_cancel_right (z : Int) |>.mp h'
  exact Int.ofNat.inj (by simpa only [Int.ofNat_eq_coe, Int.natCast_emod] using this)
theorem mix_add' {m x y z : Nat} (h : (z + x) % m = (z + y) % m) : x % m = y % m := by
  rw [Nat.add_comm z x, Nat.add_comm z y] at h; exact mix_add h

theorem mix_mul {m x y c : Nat} (d : Nat) (e : c * d % m = 1 % m) (h : (x * c) % m = (y * c) % m) : x % m = y % m := by
  have h' : x * c * d % m = y * c * d % m := by rw [Nat.mul_mod (x * c), h, ← Nat.mul_mod]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod x, Nat.mul_mod y, e, ← Nat.mul_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mul_one] at h'
  exact h'
theorem mix_mul' {m x y c : Nat} (d : Nat) (e : c * d % m = 1 % m) (h : (c * x) % m = (c * y) % m) : x % m = y % m := by
  rw [Nat.mul_comm c x, Nat.mul_comm c y] at h; exact mix_mul d e h

theorem mix_xor {k x y z : Nat} (h : (x ^^^ z) % 2 ^ k = (y ^^^ z) % 2 ^ k) : x % 2 ^ k = y % 2 ^ k := by
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow] at h
  have := congrArg (· ^^^ z % 2 ^ k) h
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
theorem mix_xor' {k x y z : Nat} (h : (z ^^^ x) % 2 ^ k = (z ^^^ y) % 2 ^ k) : x % 2 ^ k = y % 2 ^ k := by
  rw [Nat.xor_comm z x, Nat.xor_comm z y] at h; exact mix_xor h
theorem mix_xor_zero {x y z : Nat} (h : (x ^^^ z) % 0 = (y ^^^ z) % 0) : x % 0 = y % 0 := by
  rw [Nat.mod_zero, Nat.mod_zero] at h ⊢
  have := congrArg (· ^^^ z) h
  simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
theorem mix_xor_zero' {x y z : Nat} (h : (z ^^^ x) % 0 = (z ^^^ y) % 0) : x % 0 = y % 0 := by
  rw [Nat.xor_comm z x, Nat.xor_comm z y] at h; exact mix_xor_zero h

/-- A number and its high bits, as in `x ^= x >> 33`. -/
theorem mix_shift {k x y : Nat} (pos : 0 < k) (h : (x ^^^ x >>> k) % 0 = (y ^^^ y >>> k) % 0) : x % 0 = y % 0 := by
  rw [Nat.mod_zero, Nat.mod_zero] at h ⊢
  have all : ∀ n x y : Nat, x < n → y < n → x ^^^ x >>> k = y ^^^ y >>> k → x = y := by
    intro n
    induction n with
    | zero => intro x y h; omega
    | succ n ih =>
      intro x y hx hy h
      have less (z : Nat) (hz : z < n + 1) : z >>> k < n ∨ z = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
        by_cases zero : z = 0
        · exact .inr zero
        · exact .inl (Nat.lt_of_lt_of_le (Nat.div_lt_self (by omega) this) (by omega))
      have high : x >>> k = y >>> k := by
        have h' := congrArg (· >>> k) h
        simp only [Nat.shiftRight_xor_distrib] at h'
        rcases less x hx with a | a <;> rcases less y hy with b | b
        · exact ih _ _ a b h'
        · subst b; exact ih _ _ a (by rw [Nat.zero_shiftRight]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) a) h'
        · subst a; exact ih _ _ (by rw [Nat.zero_shiftRight]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) b) b h'
        · rw [a, b]
      rw [high] at h
      have := congrArg (· ^^^ y >>> k) h
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
  exact all (x + y + 1) x y (by omega) (by omega) h
theorem mix_shift' {k x y : Nat} (pos : 0 < k) (h : (x >>> k ^^^ x) % 0 = (y >>> k ^^^ y) % 0) : x % 0 = y % 0 := by
  rw [Nat.xor_comm, Nat.xor_comm (y >>> k)] at h; exact mix_shift pos h

theorem mix_small {m x y : Nat} (hx : x < m) (hy : y < m) (h : x % m = y % m) : x % 0 = y % 0 := by
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ← Nat.mod_zero x, ← Nat.mod_zero y] at h

theorem word_add {x y z : BitVec w} (h : x + z = y + z) : x = y := BitVec.add_right_inj z |>.mp (by rw [BitVec.add_comm z, BitVec.add_comm z]; exact h)
theorem word_add' {x y z : BitVec w} (h : z + x = z + y) : x = y := BitVec.add_right_inj z |>.mp h
theorem word_mul {x y c : BitVec w} (d : BitVec w) (e : c * d = 1#w) (h : x * c = y * c) : x = y := by
  have h' := congrArg (· * d) h
  simpa only [BitVec.mul_assoc, e, BitVec.mul_one] using h'
theorem word_mul' {x y c : BitVec w} (d : BitVec w) (e : c * d = 1#w) (h : c * x = c * y) : x = y :=
  word_mul d e (by rw [BitVec.mul_comm x, BitVec.mul_comm y]; exact h)
theorem word_xor {x y z : BitVec w} (h : x ^^^ z = y ^^^ z) : x = y := by
  have h' := congrArg (· ^^^ z) h
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using h'
theorem word_xor' {x y z : BitVec w} (h : z ^^^ x = z ^^^ y) : x = y := by
  rw [BitVec.xor_comm z, BitVec.xor_comm z] at h; exact word_xor h
theorem word_shift {k : Nat} {x y : BitVec w} (pos : 0 < k) (h : x ^^^ x >>> k = y ^^^ y >>> k) : x = y := by
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight] at h'
  exact BitVec.eq_of_toNat_eq (mix_end (mix_shift pos (mix_start h')))
theorem word_shift' {k : Nat} {x y : BitVec w} (pos : 0 < k) (h : x >>> k ^^^ x = y >>> k ^^^ y) : x = y := by
  rw [BitVec.xor_comm, BitVec.xor_comm (y >>> k)] at h; exact word_shift pos h

section Mixing

open Lean Meta Elab Tactic RuleArithmetic Search

theorem below_mod {x n m : Nat} (pos : 0 < n) (h : n ≤ m) : x % n < m := Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) h
theorem below_shift {x k m : Nat} (h : x < m) : x >>> k < m := Nat.lt_of_le_of_lt (Nat.shiftRight_le x k) h

/-- A proof of `e < 2 ^ w`. -/
partial def below? (w : Nat) (e : Expr) : TacticM (Option Expr) := do
  let limit := mkNatLit (2 ^ w)
  let both (rule : Name) (a b : Expr) : TacticM (Option Expr) := do
    let (some h, some k) := (← below? w a, ← below? w b) | return none
    let power ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w]
    let on (x h : Expr) : MetaM Expr := do mkExpectedTypeHint h (← mkAppM ``LT.lt #[x, power])
    mkExpectedTypeHint (← mkAppM rule #[← on a h, ← on b k]) (← mkAppM ``LT.lt #[e, limit])
  match e.getAppFnArgs with
  | (``HMod.hMod, #[_, _, _, _, x, n]) =>
    let some k := n.nat? | linear? (← mkAppM ``LT.lt #[e, limit])
    if k == 0 || k > 2 ^ w then return ← linear? (← mkAppM ``LT.lt #[e, limit])
    return some (← mkAppOptM ``below_mod #[x, n, limit, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, n]), ← mkDecideProof (← mkAppM ``LE.le #[n, limit])])
  | (``HXor.hXor, #[_, _, _, _, a, b]) => both ``Nat.xor_lt_two_pow a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) => both ``Nat.or_lt_two_pow a b
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) =>
    let some h ← below? w a | return none
    return some (← mkAppOptM ``below_shift #[a, k, limit, h])
  | _ => linear? (← mkAppM ``LT.lt #[e, limit])

/-- The inverse of an odd number modulo `2 ^ w`. -/
def inverse (c w : Nat) : Nat := Id.run do
  let m : Int := 2 ^ w
  let mut d : Int := c
  for _ in [0:w.log2 + 1] do d := d * (2 - c * d) % m
  return d.toNat

/-- A constant can come first, as in `(x ^ 61) ^ (x >> 16)`. -/
theorem mix_constant {x y z z' c m : Nat} (h : (x ^^^ c ^^^ z) % m = (y ^^^ c ^^^ z') % m) : (x ^^^ z ^^^ c) % m = (y ^^^ z' ^^^ c) % m := by
  have swap (u v : Nat) : u ^^^ v ^^^ c = u ^^^ c ^^^ v := by rw [Nat.xor_assoc, Nat.xor_comm v c, ← Nat.xor_assoc]
  rwa [swap x z, swap y z']

theorem mix_any {x y : Nat} (m : Nat) (h : x % 0 = y % 0) : x % m = y % m := by rw [mix_end h]
theorem mix_word {w a b : Nat} (h : BitVec.ofNat w a = BitVec.ofNat w b) : a % 2 ^ w = b % 2 ^ w := by
  simpa using congrArg BitVec.toNat h

/- What an operation on words does to the numbers that they stand for. The rules
in Lean's library hold by definition, and simp uses that. The kernel then checks
them by counting down from the size of a word. -/
theorem count_ofNat (w x : Nat) : (BitVec.ofNat w x).toNat = x % 2 ^ w := by rw [BitVec.toNat_ofNat]
theorem count_sub (x y : BitVec w) : (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := by rw [BitVec.toNat_sub]
theorem count_not (x : BitVec w) : (~~~x).toNat = 2 ^ w - 1 - x.toNat := by rw [BitVec.toNat_not]
theorem count_add (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w := by rw [BitVec.toNat_add]
theorem count_mul (x y : BitVec w) : (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w := by rw [BitVec.toNat_mul]
theorem count_shift (x : BitVec w) (k : Nat) : (x <<< k).toNat = (x.toNat * 2 ^ k) % 2 ^ w := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

def literal? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?

/-- A shift count, which the model can limit to the size of the word. -/
def shiftCount? (k : Expr) : Option Nat := match k.getAppFnArgs with
  | (``Min.min, #[_, _, a, b]) => return min (← literal? a) (← literal? b)
  | _ => literal? k

/-- `e`, a number or a word that counts modulo `2 ^ w`, as `c * x + d` for some
number `x`, such as `~k + k<<15`. -/
partial def linearIn? (w : Nat) (e : Expr) : Option (Nat × Option Expr × Nat) :=
  let m := 2 ^ w
  let times (k : Nat) (e : Expr) := do
    let (c, x, d) ← linearIn? w e
    return (c * k % m, x, d * k % m)
  let sum (p q : Nat × Option Expr × Nat) := do
    let ((c, x, d), (c', x', d')) := (p, q)
    if let (some x, some x') := (x, x') then unless x == x' do none
    return ((c + c') % m, x <|> x', (d + d') % m)
  let known := match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do sum (← linearIn? w a) (← linearIn? w b)
    | (``HSub.hSub, #[α, _, _, _, a, b]) => if α.isConstOf ``Nat then none else do sum (← linearIn? w a) (← times (m - 1) b)
    | (``Complement.complement, #[_, _, a]) => do sum (← times (m - 1) a) (0, none, m - 1)
    | (``HMod.hMod, #[_, _, _, _, a, n]) => do
      let n ← literal? n
      if n != 0 && n % m == 0 then linearIn? w a else none
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) => do
      let k ← shiftCount? k
      if k < w then times (2 ^ k) a else none
    | (``HMul.hMul, #[_, _, _, _, a, b]) => match linearIn? w a, linearIn? w b with
      | some (_, none, k), _ => times k b
      | _, some (_, none, k) => times k a
      | _, _ => none
    | (``BitVec.toNat, #[_, v]) => match linearIn? w v with
      | some (1, some x, 0) => if x == v then none else some (1, some x, 0)
      | known => known
    | (``BitVec.ofNat, #[n, a]) => if literal? n == some w then linearIn? w a else none
    | _ => none
  match literal? e with
  | some n => some (0, none, n % m)
  | none => known <|> some (1, some e, 0)

/-- From `h : a % m = b % m`, where both sides count the same odd multiple of a
number, the same equation between these numbers times that multiple. -/
def sameMultiple? (w : Nat) (a b h : Expr) : TacticM (Option Expr) := do
  let (some (c, some x, d), some (c', some y, d')) := (linearIn? w a, linearIn? w b) | return none
  unless c == c' && d == d' && c % 2 == 1 && x != a && y != b do return none
  let m := mkNatLit (2 ^ w)
  -- Only numbers have a place in the equation between whole numbers.
  unless (← inferType x).isConstOf ``Nat && (← inferType y).isConstOf ``Nat do return none
  let mod (e : Expr) : MetaM Expr := mkAppM ``HMod.hMod #[e, m]
  let whole (x : Expr) : MetaM Expr := do mod (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, mkNatLit c], mkNatLit d])
  -- One side at a time, for any number in place of `x`, which can be a long term.
  let count (a x : Expr) : TacticM (Option Expr) := do
    let fact ← withLocalDeclD `x (mkConst ``Nat) fun u => do
      mkForallFVars #[u] (← mkEq (← mod (a.replace fun e => if e == x then some u else none)) (← whole u))
    let g ← withLCtx {} {} <| mkFreshExprSyntheticOpaqueMVar fact
    let rest ← try Tactic.run g.mvarId! (evalTactic (← `(tactic| (
        intro x
        (try simp only [Nat.min_def, Nat.reduceLeDiff, ↓reduceIte, count_ofNat, count_sub, count_not, count_add, count_mul,
          count_shift, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceMod])
        omega)))) catch _ => return none
    unless rest.isEmpty do return none
    return some (mkApp (← instantiateMVars g) x)
  let (some left, some right) := (← count a x, ← count b y) | return none
  return some (← mkAppM ``mix_add #[← mkEqTrans (← mkEqSymm left) (← mkEqTrans h right)])

/-- Undo the steps in `h : a % m = b % m` and return the equation that is left. -/
partial def unmix (h : Expr) : TacticM Expr := do
  let some (_, l, r) := (← instantiateMVars (← inferType h)).eq? | return h
  let (``HMod.hMod, #[_, _, _, _, a, m]) := l.getAppFnArgs | return h
  let (``HMod.hMod, #[_, _, _, _, b, _]) := r.getAppFnArgs | return h
  let some n := m.nat? | return h
  let w := n.log2
  unless n == 0 || n == 2 ^ w do return h
  let isZero (n k : Nat) : MetaM Expr := do mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit n, mkNatLit k]) (mkNatLit 0))
  -- `h` with the modulus as a power of two, which the rules for `^` need
  let power : MetaM Expr := do
    let p ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w]
    mkExpectedTypeHint h (← mkEq (← mkAppM ``HMod.hMod #[a, p]) (← mkAppM ``HMod.hMod #[b, p]))
  let plain (h : Expr) : MetaM Expr := do
    let some (_, l, r) := (← instantiateMVars (← inferType h)).eq? | return h
    let (x, y) := (l.getArg! 4, r.getArg! 4)
    mkExpectedTypeHint h (← mkEq (← mkAppM ``HMod.hMod #[x, m]) (← mkAppM ``HMod.hMod #[y, m]))
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``HMod.hMod, #[_, _, _, _, _, p]), (``HMod.hMod, #[_, _, _, _, _, q]) =>
    let (some p, some q) := (p.nat?, q.nat?) | return h
    unless p == q && p != 0 do return h
    if n == 0 then unmix (← mkAppM ``mix_mod_zero #[h])
    else if p == n then unmix (← mkAppM ``mix_mod_same #[h])
    else if n % p == 0 then unmix (← mkAppM ``mix_mod_small #[← isZero n p, h])
    else if p % n == 0 then unmix (← mkAppM ``mix_mod_large #[← isZero p n, h])
    else return h
  | (``HAdd.hAdd, #[_, _, _, _, x, z]), (``HAdd.hAdd, #[_, _, _, _, x', z']) =>
    if z == z' then unmix (← mkAppM ``mix_add #[h])
    else if x == x' then unmix (← mkAppM ``mix_add' #[h])
    else if n == 0 then return h
    else match ← sameMultiple? w a b h with
      | some h => unmix h
      | none => return h
  | (``HMul.hMul, #[_, _, _, _, x, z]), (``HMul.hMul, #[_, _, _, _, x', z']) =>
    let (c, rule) := if z == z' then (z.nat?, ``mix_mul) else if x == x' then (x.nat?, ``mix_mul') else (none, ``mix_mul)
    let some c := c | return h
    unless n != 0 && c % 2 == 1 do return h
    let d := mkNatLit (inverse c w)
    let one ← mkAppM ``HMod.hMod #[mkNatLit 1, m]
    let e ← mkExpectedTypeHint (← mkEqRefl one) (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HMul.hMul #[mkNatLit c, d], m]) one)
    unmix (← mkAppM rule #[d, e, h])
  | (``HXor.hXor, #[_, _, _, _, x, z]), (``HXor.hXor, #[_, _, _, _, x', z']) =>
    let shifted (x z : Expr) : Option Expr := match z.getAppFnArgs with
      | (``HShiftRight.hShiftRight, #[_, _, _, _, y, k]) => if y == x then some k else none
      | _ => none
    if let ((``HXor.hXor, #[_, _, _, _, y, c]), (``HXor.hXor, #[_, _, _, _, y', c'])) := (x.getAppFnArgs, x'.getAppFnArgs) then
      if c == c' && (literal? c).isSome && (shifted y z).isSome && (shifted y' z').isSome then
        return ← unmix (← mkAppM ``mix_constant #[h])
    let mut found := none
    for (x, z, x', z', rule) in [(x, z, x', z', ``mix_shift), (z, x, z', x', ``mix_shift')] do
      if let (some k, some k') := (shifted x z, shifted x' z') then if k == k' then found := some (k, rule)
    if let some (k, rule) := found then
      let pos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, k])
      if n == 0 then return ← unmix (← mkAppM rule #[pos, h])
      let (some s, some t) := (← below? w a, ← below? w b) | return h
      return ← unmix (← mkAppM rule #[pos, ← mkAppM ``mix_small #[s, t, h]])
    if z == z' then unmix (← if n == 0 then mkAppM ``mix_xor_zero #[h] else do plain (← mkAppM ``mix_xor #[← power]))
    else if x == x' then unmix (← if n == 0 then mkAppM ``mix_xor_zero' #[h] else do plain (← mkAppM ``mix_xor' #[← power]))
    else return h
  | (``BitVec.toNat, #[v, _]), (``BitVec.toNat, #[v', _]) =>
    let (some v, some v') := (v.nat?, v'.nat?) | return h
    unless n == 0 && v == v' do return h
    let m := mkNatLit (2 ^ v)
    let some h' ← sameMultiple? v a b (← mkExpectedTypeHint (← mkAppM ``mix_any #[m, h])
      (← mkEq (← mkAppM ``HMod.hMod #[a, m]) (← mkAppM ``HMod.hMod #[b, m]))) | return h
    unmix h'
  | _, _ => return h

/-- Undo the steps in `h : a = b`, where `a` and `b` are words. -/
partial def unmixWords (h : Expr) : TacticM Expr := do
  let some (α, a, b) := (← instantiateMVars (← inferType h)).eq? | return h
  let some w := (α.getArg! 0).nat? | return h
  match a.getAppFnArgs, b.getAppFnArgs with
  | (``BitVec.ofNat, #[_, x]), (``BitVec.ofNat, #[_, y]) =>
    let m := mkNatLit (2 ^ w)
    let start ← mkExpectedTypeHint (← mkAppM ``mix_word #[h]) (← mkEq (← mkAppM ``HMod.hMod #[x, m]) (← mkAppM ``HMod.hMod #[y, m]))
    let left ← unmix start
    return if left == start then h else left
  | (``HAdd.hAdd, #[_, _, _, _, x, z]), (``HAdd.hAdd, #[_, _, _, _, x', z']) =>
    if z == z' then unmixWords (← mkAppM ``word_add #[h])
    else if x == x' then unmixWords (← mkAppM ``word_add' #[h])
    else return h
  | (``HMul.hMul, #[_, _, _, _, x, z]), (``HMul.hMul, #[_, _, _, _, x', z']) =>
    let (c, rule) := if z == z' then (z, ``word_mul) else (x, ``word_mul')
    unless z == z' || x == x' do return h
    let some ⟨_, v⟩ ← getBitVecValue? c | return h
    unless v.toNat % 2 == 1 do return h
    let d := toExpr (BitVec.ofNat w (inverse v.toNat w))
    let e ← mkDecideProof (← mkEq (← mkAppM ``HMul.hMul #[c, d]) (toExpr (BitVec.ofNat w 1)))
    unmixWords (← mkAppM rule #[d, e, h])
  | (``HXor.hXor, #[_, _, _, _, x, z]), (``HXor.hXor, #[_, _, _, _, x', z']) =>
    let shifted (x z : Expr) : Option Nat := do
      let (``HShiftRight.hShiftRight, #[_, _, _, _, y, k]) := z.getAppFnArgs | none
      if y == x then k.nat? else none
    for (x, z, x', z', rule) in [(x, z, x', z', ``word_shift), (z, x, z', x', ``word_shift')] do
      if let some k := shifted x z then
        if k != 0 && shifted x' z' == some k then
          return ← unmixWords (← mkAppM rule #[← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit k]), h])
    if z == z' then unmixWords (← mkAppM ``word_xor #[h])
    else if x == x' then unmixWords (← mkAppM ``word_xor' #[h])
    else return h
  | _, _ => return h

/-- Undo the steps of a hash in each equation that is known, and forget them. -/
elab "unmix" : tactic => do
  let mut found := false
  for d in (← withMainContext getLCtx).decls.toArray.reduceOption do
    if d.isImplementationDetail then continue
    let some (α, _, _) := (← withMainContext do instantiateMVars d.type).eq? | continue
    let word := α.isAppOfArity ``BitVec 1
    unless word || α.isConstOf ``Nat do continue
    let h ← withMainContext do if word then unmixWords d.toExpr else do
      let start ← mkAppM ``mix_start #[d.toExpr]
      let h ← unmix start
      if h == start then return d.toExpr
      let some (_, l, _) := (← instantiateMVars (← inferType h)).eq? | return h
      if (l.getArg! 5).nat? == some 0 then mkAppM ``mix_end #[h] else return h
    if h == d.toExpr then continue
    found := true
    learn (pure h)
    replaceMainGoal [← (← getMainGoal).tryClear d.fvarId]
  unless found do throwError "no steps to undo"

theorem or_parts {k x y : Nat} (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : x ||| y = x + y := by
  have := Nat.shiftLeft_add_eq_or_of_lt hy (x >>> k)
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx)] at this
  exact this.symm

theorem or_parts' {k x y : Nat} (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : y ||| x = x + y := by
  rw [Nat.or_comm]; exact or_parts hx hy

/-- Write `a << 32 | b` as a sum when `b` has only the low bits. -/
elab "join_parts" : tactic => do
  let place (x : Expr) : Option Nat := do
    let x := if x.isAppOfArity ``HMod.hMod 6 then x.getArg! 4 else x
    let (``HShiftLeft.hShiftLeft, #[_, _, _, _, _, k]) := x.getAppFnArgs | none
    k.nat?
  let mut found := false
  for _ in [0:8] do
    let mut proof? := none
    for e in ← allTerms do
      if proof?.isSome || e.hasLooseBVars then continue
      let (``HOr.hOr, #[α, _, _, _, a, b]) := e.getAppFnArgs | continue
      unless α.isConstOf ``Nat do continue
      for (x, y, rule) in [(a, b, ``or_parts), (b, a, ``or_parts')] do
        if proof?.isSome then continue
        let some k := place x | continue
        let small? ← withMainContext do below? k y
        let some small := small? | continue
        let power ← withMainContext <| mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
        let goal ← withMainContext do mkEq (← mkAppM ``HMod.hMod #[x, power]) (mkNatLit 0)
        let m ← withMainContext <| mkFreshExprSyntheticOpaqueMVar goal
        let rest ← try Tactic.run m.mvarId! (evalTactic (← `(tactic| (simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega)))) catch _ => continue
        unless rest.isEmpty do continue
        proof? := some (← withMainContext do
          mkAppM rule #[← instantiateMVars m, ← mkExpectedTypeHint small (← mkAppM ``LT.lt #[y, power])])
    let some proof := proof? | break
    replaceBy (pure proof)
    found := true
  unless found do throwError "no parts"

/-- Write an equation between results of machine arithmetic with whole numbers. -/
macro "plain_steps" : tactic => `(tactic| simp only [BitVec.toNat_eq, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_xor,
  BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat,
  BitVec.toNat_ofInt, Int.cast_ofNat_Int, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, ↓reduceIte] at *)

/-- Prove that a hash differs: if it did not, the inputs would be equal. A rule
can also say that hashes are equal exactly if the inputs are. -/
macro "mixed" : tactic => `(tactic| (
  first
  | intro same
  | (rw [decide_eq_decide]; refine ⟨fun same => by rw [same], fun same => ?_⟩)
  (try simp only [BitVec.toInt_inj] at same)
  (try unmix)
  (try plain_steps)
  (try join_parts)
  first
  | (simp only [Nat.shiftLeft_eq, BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.reducePow, Int.reducePow] at * <;> omega)
  | omega
  | bits))

end Mixing

/-- A shift to the left multiplies a signed number. -/
theorem toInt_shiftLeft (w n : Nat) (x : BitVec w) : (x <<< n).toInt = (BitVec.ofInt w (x.toInt * (2 ^ n : Nat))).toInt := by
  congr 1
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

/-- Joining a shifted number with one that fits below it adds them, as in
`int(b[0])<<8 | int(b[1])`. -/
theorem or_low (w n : Nat) (x y : BitVec w) (h : y.toNat < 2 ^ n) : x <<< n ||| y = x <<< n + y := by
  have apart : (x <<< n) &&& y = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hn : i < n
    · simp [hn]
    · have : y.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ apart).symm

theorem or_low_left (w n : Nat) (x y : BitVec w) (h : y.toNat < 2 ^ n) : y ||| x <<< n = x <<< n + y := by
  rw [BitVec.or_comm, or_low w n x y h]

set_option linter.unusedSimpArgs false in
/-- Prove a goal that compares shifts of signed numbers with products. -/
macro "signed_shifts" : tactic => `(tactic| (
  (try simp (disch := (simp only [BitVec.toNat_ofNat]; omega)) only [BitVec.ofInt_toInt, or_low, or_low_left] at *)
  simp only [toInt_shiftLeft, BitVec.toInt_add, Nat.reducePow, Int.cast_ofNat_Int] at *
  settle))

end RuleBits
