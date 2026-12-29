/- Short definitions of the functions of package time. A valid time counts
   nanoseconds since the start of year 1. Its field ext can also hold a reading of
   the monotonic clock. Its field loc is the address of a time zone: 0 or 1 is UTC
   and 2 is the zone of the computer, see time_zones.go. TestTimeSource proves that each definition equals the model
   of Go's source for valid times. -/
namespace Vergo.Time
def mono (t : TIME) : Prop := 2^63 ≤ t.«f_wall».toNat
instance (t : TIME) : Decidable (mono t) := inferInstanceAs (Decidable (_ ≤ _))
def second (t : TIME) : Int :=
  if mono t then 59453308800 + ((t.«f_wall».toNat / 2^30 % 2^33 : Nat) : Int) else t.«f_ext»
def nanosecond (t : TIME) : Int := ((t.«f_wall».toNat % 2^30 : Nat) : Int)
def total (t : TIME) : Int := second t * 1000000000 + nanosecond t
def InRange (d : Int) : Prop := -9223372036854775808 ≤ d ∧ d ≤ 9223372036854775807
instance (d : Int) : Decidable (InRange d) := inferInstanceAs (Decidable (_ ∧ _))
def Valid (t : TIME) : Prop :=
  nanosecond t < 1000000000 ∧ (mono t ∨ t.«f_wall».toNat < 2^30) ∧ InRange t.«f_ext»
instance (t : TIME) : Decidable (Valid t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def wrap64 (n : Int) : Int := (BitVec.ofInt 64 n).toInt

def wall (n : Int) : TIME := ⟨BitVec.ofNat 64 (n % 1000000000).toNat, n / 1000000000, 0⟩
def reading (n ext : Int) : TIME :=
  ⟨BitVec.ofNat 64 (2^63 + (n / 1000000000 - 59453308800).toNat * 2^30 + (n % 1000000000).toNat), ext, 0⟩
/-- The same moment in the time zone whose address is `loc`. -/
def zoned (t : TIME) (loc : BitVec 64) : TIME := ⟨t.«f_wall», t.«f_ext», loc⟩

-- A time that unknown code returns. See Answers.lean.
opaque rawAnswer (key : List (BitVec 8)) (part : Nat) : { t : TIME // Valid t } := ⟨⟨0, 0, 0⟩, by decide⟩
def answer (key : List (BitVec 8)) (part : Nat) : TIME := (rawAnswer key part).val

-- What a function returns for a time that is not valid. Lean cannot look inside
-- an opaque definition, so a proof that uses one holds whatever it returns.
instance : Inhabited TIME := ⟨⟨0, 0, 0⟩⟩
opaque otherAdd (t : TIME) (d : Int) : TIME
opaque otherSub (t u : TIME) : Int
opaque otherIsZero (t : TIME) : Bool
opaque otherUnix (t : TIME) : Int
opaque otherUnixMilli (t : TIME) : Int
opaque otherUnixMicro (t : TIME) : Int
opaque otherUnixNano (t : TIME) : Int
opaque otherMoved (t : TIME) : TIME
opaque otherFromUnix (sec nsec : Int) : TIME
opaque otherFromMilli (msec : Int) : TIME

-- Lean compares two models of a caller by computing, which would go on inside
-- these definitions and fail at the size of the numbers. Only hide_eq looks inside.
opaque lock : { f : (α : Type) → α → α // ∀ α x, f α x = x } := ⟨fun _ x => x, fun _ _ => rfl⟩
def hide {α : Type} (x : α) : α := lock.1 α x
theorem hide_eq {α : Type} (x : α) : hide x = x := lock.2 α x

/-- What Sub looks at: two monotonic readings, or else the wall clock. For the
comparisons, `order` has the same sign for valid times. -/
def gap (t u : TIME) : Int := if mono t ∧ mono u then t.«f_ext» - u.«f_ext» else total t - total u

def order (t u : TIME) : Int :=
  if mono t ∧ mono u then t.«f_ext» - u.«f_ext»
  else if second t = second u then nanosecond t - nanosecond u else second t - second u

def add (t : TIME) (d : Int) : TIME := zoned (hide (
  if Valid t ∧ InRange d then
    if mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d) then
      reading (total t + d) (t.«f_ext» + d)
    else if total t + d < -9223372036854775808000000000 then
      wall (-9223372036854775807000000000 + (total t + d) % 1000000000)
    else if 9223372036854775808000000000 ≤ total t + d then
      wall (9223372036854775807000000000 + (total t + d) % 1000000000)
    else wall (total t + d)
  else otherAdd t d)) t.«f_loc»
def sub (t u : TIME) : Int := hide (
  if Valid t ∧ Valid u then
    if gap t u < -9223372036854775808 then -9223372036854775808
    else if 9223372036854775807 < gap t u then 9223372036854775807
    else gap t u
  else otherSub t u)
-- The comparisons are the same for every time, valid or not.
def compare (t u : TIME) : Int := hide (if order t u < 0 then -1 else if 0 < order t u then 1 else 0)
def before (t u : TIME) : Bool := decide (compare t u < 0)
def after (t u : TIME) : Bool := decide (0 < compare t u)
def equal (t u : TIME) : Bool := decide (compare t u = 0)
theorem compare_facts (t u : TIME) : compare u t = -compare t u ∧ -1 ≤ compare t u ∧ compare t u ≤ 1 := by
  unfold compare; simp only [hide_eq]
  have : order u t = -order t u := by
    unfold order
    by_cases m : mono t ∧ mono u
    · rw [if_pos m, if_pos m.symm]; omega
    · rw [if_neg m, if_neg fun h => m h.symm]; repeat' split
      all_goals omega
  rw [this]; repeat' split
  all_goals omega
def isZero (t : TIME) : Bool := hide (
  if Valid t then decide (total t = 0) else otherIsZero t)
theorem zero_isZero : isZero ⟨0, 0, 0⟩ = true := by unfold isZero; rw [hide_eq, if_pos (by decide)]; decide
def unix (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000000000 - 62135596800) else otherUnix t)
def unixMilli (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000000 - 62135596800000) else otherUnixMilli t)
def unixMicro (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000 - 62135596800000000) else otherUnixMicro t)
def unixNano (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t - 62135596800000000000) else otherUnixNano t)
/-- What In does to a time, except for the name of UTC. -/
def moved (t : TIME) (loc : BitVec 64) : TIME := zoned (hide (
  if Valid t then wall (total t) else otherMoved t)) loc
def utc (t : TIME) : TIME := moved t 0
def loc (t : TIME) : TIME := moved t 2
def nano (t : TIME) : Int := hide (nanosecond t)
def fromUnix (sec nsec : Int) : TIME := zoned (hide (
  if InRange sec ∧ InRange nsec then
    wall (wrap64 (sec + nsec / 1000000000 + 62135596800) * 1000000000 + nsec % 1000000000)
  else otherFromUnix sec nsec)) 2
def fromMilli (msec : Int) : TIME := zoned (hide (
  if InRange msec then wall (msec * 1000000 + 62135596800000000000) else otherFromMilli msec)) 2
end Vergo.Time
