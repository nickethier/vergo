
structure Window where
  data : List Nat
  spare : List Nat
  origin : Nat
  offset : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Storage
abbrev Grow := Nat → Nat → Nat
abbrev Edge := Option (Sum Window (List Window))
def borrow (x : Window) (i : Nat) : Window := { x with origin := i, offset := 0 }
def len (x : Window) := x.data.length
def cap (x : Window) := x.data.length + x.spare.length
def head (x : Window) := x.data.headD 0
def read (x : Window) (i : Nat) := Vergo.read x.data i
def store (x : Window) (i v : Nat) := {x with data := x.data.set i v}
def alloc (n m : Nat) : Window := ⟨List.replicate n 0, List.replicate (m-n) 0, 0, 0⟩
def window (x : Window) (l h m : Nat) : Window :=
  let all := x.data ++ x.spare
  ⟨(all.take h).drop l, (all.take m).drop h, x.origin, x.offset+l⟩
def copyAt (x dst src : Window) : Window :=
  let all := x.data ++ x.spare
  let written := src.data.take dst.data.length
  let new := all.take dst.offset ++ written ++ all.drop (dst.offset + written.length)
  ⟨new.take x.data.length, new.drop x.data.length, x.origin, x.offset⟩
def copied (dst src : Window) := min (len dst) (len src)
def refresh (root old : Window) :=
  window root old.offset (old.offset + len old) (old.offset + cap old)
def observe (root dst extended : Window) :=
  if len extended ≤ cap dst then
    copyAt root { dst with data := dst.data ++ dst.spare } extended
  else root
def extend (grow : Grow) (x y : Window) : Window :=
  let n := x.data.length + y.data.length
  let tail := if y.data.length ≤ x.spare.length then x.spare.drop y.data.length
              else List.replicate (grow (cap x) n) 0
  ⟨x.data ++ y.data, tail, 0, if y.data.length ≤ x.spare.length then x.offset else 0⟩
def clearSpare (x dst : Window) : Window :=
  { x with spare := List.replicate (len dst) 0 ++ x.spare.drop (len dst) }
-- Storage keeps machine ints as unsigned bit patterns. For valid windows,
-- negative indices exceed every capacity, so bounds use Nat ordering.
def add (limit a b : Nat) := Vergo.wrap (a+b) (2*limit)
@[simp] theorem add_of_lt {limit a b : Nat} (h : a+b < limit) : add limit a b = a+b :=
  Nat.mod_eq_of_lt (by omega)
def signedLt (limit a b : Nat) :=
  decide (Vergo.signedWord a (2*limit) limit < Vergo.signedWord b (2*limit) limit)
def signedGt (limit a b : Nat) := signedLt limit b a
def lt (a b : Nat) := decide (a < b)
def gt (a b : Nat) := decide (a > b)
def eq (a b : Nat) := decide (a = b)
def ne (a b : Nat) := decide (a ≠ b)

def run (step : List Window → Edge) : Nat → Edge → Option Window
  | _, none => none
  | _, some (.inl result) => some result
  | 0, some (.inr _) => none
  | n+1, some (.inr slots) => run step n (step slots)
end Storage

namespace Storage
-- The policy returns *surplus cells*, not total capacity. We need its
-- guarantee only on branches that allocate, for representable requests.
def ValidGrowth (limit : Nat) (grow : Grow) : Prop :=
  ∀ old requested, old < requested → requested < limit →
    requested + grow old requested < limit

theorem exact_growth (limit : Nat) : ValidGrowth limit (fun _ _ => 0) :=
  fun _ _ _ h => h

def cells (x : Window) := x.data ++ x.spare

theorem cells_length (x : Window) : (cells x).length = cap x :=
  List.length_append

theorem window_shape (x : Window) {l h m : Nat}
    (lo : l ≤ h) (hi : h ≤ m) (bound : m ≤ cap x) :
    len (window x l h m) = h - l ∧ cap (window x l h m) = m - l ∧
    (window x l h m).origin = x.origin ∧ (window x l h m).offset = x.offset + l := by
  simp [window, len, cap] at *
  omega

theorem extend_reuse (grow : Grow) (x y : Window)
    (fits : len x + len y ≤ cap x) :
    cap (extend grow x y) = cap x ∧
    (extend grow x y).data = x.data ++ y.data ∧
    (extend grow x y).spare = x.spare.drop (len y) ∧
    (extend grow x y).offset = x.offset := by
  have h : y.data.length ≤ x.spare.length := Nat.le_of_add_le_add_left fits
  simp [extend, cap, len, h]
  omega

theorem extend_growth (grow : Grow) (x y : Window)
    (needs : cap x < len x + len y) :
    cap (extend grow x y) = len x + len y + grow (cap x) (len x + len y) ∧
    (extend grow x y).data = x.data ++ y.data ∧
    (extend grow x y).spare = List.replicate (grow (cap x) (len x + len y)) 0 ∧
    (extend grow x y).offset = 0 ∧ (extend grow x y).origin = 0 := by
  have h : ¬ y.data.length ≤ x.spare.length := by unfold cap len at needs; omega
  simp [extend, cap, len, h]

theorem extend_representable {limit : Nat} {grow : Grow}
    (policy : ValidGrowth limit grow) (x y : Window)
    (old : x.offset + cap x < limit) (requested : len x + len y < limit) :
    (extend grow x y).offset + cap (extend grow x y) < limit := by
  by_cases fits : len x + len y ≤ cap x
  · obtain ⟨c, _, _, off⟩ := extend_reuse grow x y fits
    rwa [off, c]
  · have needs := Nat.lt_of_not_ge fits
    obtain ⟨c, _, _, off, _⟩ := extend_growth grow x y needs
    rw [off, Nat.zero_add, c]
    exact policy _ _ needs requested

theorem observe_growth (grow : Grow) (root dst src : Window)
    (needs : cap dst < len dst + len src) :
    observe root dst (extend grow dst src) = root := by
  unfold len at needs
  simp [observe, len, extend, Nat.not_le_of_lt needs]

-- A copy reads the source snapshot before replacing the destination interval.
-- The prefix and suffix include spare cells, even outside the visible length.
theorem copyAt_cells (root dst src : Window) :
    cells (copyAt root dst src) =
      (cells root).take dst.offset ++ src.data.take (len dst) ++
      (cells root).drop (dst.offset + copied dst src) := by
  simp [cells, copyAt, copied, len]

theorem observe_reuse (grow : Grow) (root dst src : Window)
    (fits : len dst + len src ≤ cap dst) :
    cells (observe root dst (extend grow dst src)) =
      (cells root).take dst.offset ++ (dst.data ++ src.data) ++
      (cells root).drop (dst.offset + (len dst + len src)) := by
  have h : len (extend grow dst src) ≤ cap dst := by
    simpa [len, extend] using fits
  rw [observe, if_pos h, copyAt_cells]
  simp only [copied, len, extend, List.length_append]
  unfold cap len at fits
  have bound : (dst.data ++ src.data).length ≤ dst.data.length + dst.spare.length := by
    simpa using fits
  rw [List.take_of_length_le bound, Nat.min_eq_right fits]

theorem observe_shape (grow : Grow) (root dst src : Window)
    (bound : dst.offset + cap dst ≤ cap root) :
    cap (observe root dst (extend grow dst src)) = cap root ∧
    len (observe root dst (extend grow dst src)) = len root ∧
    (observe root dst (extend grow dst src)).origin = root.origin ∧
    (observe root dst (extend grow dst src)).offset = root.offset := by
  by_cases fits : len dst + len src ≤ cap dst
  · have c := congrArg List.length (observe_reuse grow root dst src fits)
    simp only [cells_length, List.length_append, List.length_take, List.length_drop] at c
    have keep : cap (observe root dst (extend grow dst src)) = cap root := by
      unfold len at *
      omega
    refine ⟨keep, ?_⟩
    have h : len (extend grow dst src) ≤ cap dst := by simpa [len, extend] using fits
    rw [observe, if_pos h] at keep ⊢
    simp only [copyAt, len, cap, List.length_take, List.length_drop, List.length_append] at keep ⊢
    exact ⟨by omega, trivial, trivial⟩
  · rw [observe_growth grow root dst src (Nat.lt_of_not_ge fits)]
    exact ⟨rfl, rfl, rfl, rfl⟩

-- A saved alias retains its original bounds. Re-read through the updated
-- root to see changes within the window, keeping the rest of the view.
theorem refresh_shape (root old : Window) (base : root.offset = 0)
    (bound : old.offset + cap old ≤ cap root) :
    len (refresh root old) = len old ∧ cap (refresh root old) = cap old ∧
    (refresh root old).origin = root.origin ∧ (refresh root old).offset = old.offset := by
  have h : len old ≤ cap old := Nat.le_add_right _ _
  simpa [refresh, base] using window_shape root (Nat.le_add_right old.offset (len old))
    (Nat.add_le_add_left h old.offset) bound
end Storage

namespace Storage
-- The ABI preserves input origin. Nilness of a borrowed result is thus
-- determined by the caller's input flags even when both lists are empty.
def isNil (inputNil : Nat → Bool) (x : Window) : Bool :=
  x.origin != 0 && inputNil x.origin

theorem window_nil (inputNil : Nat → Bool) (x : Window) (l h m : Nat) :
    isNil inputNil (window x l h m) = isNil inputNil x := rfl

theorem alloc_non_nil (inputNil : Nat → Bool) (n m : Nat) :
    isNil inputNil (alloc n m) = false := rfl

theorem extend_non_nil (inputNil : Nat → Bool) (grow : Grow) (x y : Window) :
    isNil inputNil (extend grow x y) = false := rfl
end Storage
