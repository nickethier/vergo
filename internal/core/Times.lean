/- Short definitions of the functions of package time. A valid time counts
   nanoseconds since the start of year 1. Its field ext can also hold a reading of
   the monotonic clock. TestTimeSource proves that each definition equals the model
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

def wall (n : Int) : TIME := ⟨BitVec.ofNat 64 (n % 1000000000).toNat, n / 1000000000⟩
def reading (n ext : Int) : TIME :=
  ⟨BitVec.ofNat 64 (2^63 + (n / 1000000000 - 59453308800).toNat * 2^30 + (n % 1000000000).toNat), ext⟩

-- A time that unknown code returns. See Answers.lean.
opaque rawAnswer (key : List (BitVec 8)) (part : Nat) : { t : TIME // Valid t } := ⟨⟨0, 0⟩, by decide⟩
def answer (key : List (BitVec 8)) (part : Nat) : TIME := (rawAnswer key part).val

-- What a function returns for a time that is not valid. Lean cannot look inside
-- an opaque definition, so a proof that uses one holds whatever it returns.
instance : Inhabited TIME := ⟨⟨0, 0⟩⟩
opaque otherAdd (t : TIME) (d : Int) : TIME
opaque otherSub (t u : TIME) : Int
opaque otherBefore (t u : TIME) : Bool
opaque otherAfter (t u : TIME) : Bool
opaque otherEqual (t u : TIME) : Bool
opaque otherCompare (t u : TIME) : Int
opaque otherIsZero (t : TIME) : Bool
opaque otherUnix (t : TIME) : Int
opaque otherUnixMilli (t : TIME) : Int
opaque otherUnixMicro (t : TIME) : Int
opaque otherUnixNano (t : TIME) : Int
opaque otherUTC (t : TIME) : TIME
opaque otherFromUnix (sec nsec : Int) : TIME
opaque otherFromMilli (msec : Int) : TIME

-- Lean compares two models of a caller by computing, which would go on inside
-- these definitions and fail at the size of the numbers. Only hide_eq looks inside.
opaque lock : { f : (α : Type) → α → α // ∀ α x, f α x = x } := ⟨fun _ x => x, fun _ _ => rfl⟩
def hide {α : Type} (x : α) : α := lock.1 α x
theorem hide_eq {α : Type} (x : α) : hide x = x := lock.2 α x

/-- What the comparisons and Sub look at: two monotonic readings, or else the
wall clock. -/
def gap (t u : TIME) : Int := if mono t ∧ mono u then t.«f_ext» - u.«f_ext» else total t - total u

def add (t : TIME) (d : Int) : TIME := hide (
  if Valid t ∧ InRange d then
    if mono t ∧ 59453308800000000000 ≤ total t + d ∧ total t + d < 68043243392000000000 ∧ InRange (t.«f_ext» + d) then
      reading (total t + d) (t.«f_ext» + d)
    else if total t + d < -9223372036854775808000000000 then
      wall (-9223372036854775807000000000 + (total t + d) % 1000000000)
    else if 9223372036854775808000000000 ≤ total t + d then
      wall (9223372036854775807000000000 + (total t + d) % 1000000000)
    else wall (total t + d)
  else otherAdd t d)
def sub (t u : TIME) : Int := hide (
  if Valid t ∧ Valid u then
    if gap t u < -9223372036854775808 then -9223372036854775808
    else if 9223372036854775807 < gap t u then 9223372036854775807
    else gap t u
  else otherSub t u)
def before (t u : TIME) : Bool := hide (
  if Valid t ∧ Valid u then decide (gap t u < 0) else otherBefore t u)
def after (t u : TIME) : Bool := hide (
  if Valid t ∧ Valid u then decide (0 < gap t u) else otherAfter t u)
def equal (t u : TIME) : Bool := hide (
  if Valid t ∧ Valid u then decide (gap t u = 0) else otherEqual t u)
def compare (t u : TIME) : Int := hide (
  if Valid t ∧ Valid u then if gap t u < 0 then -1 else if 0 < gap t u then 1 else 0 else otherCompare t u)
def isZero (t : TIME) : Bool := hide (
  if Valid t then decide (total t = 0) else otherIsZero t)
def unix (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000000000 - 62135596800) else otherUnix t)
def unixMilli (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000000 - 62135596800000) else otherUnixMilli t)
def unixMicro (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t / 1000 - 62135596800000000) else otherUnixMicro t)
def unixNano (t : TIME) : Int := hide (
  if Valid t then wrap64 (total t - 62135596800000000000) else otherUnixNano t)
def utc (t : TIME) : TIME := hide (
  if Valid t then wall (total t) else otherUTC t)
def fromUnix (sec nsec : Int) : TIME := hide (
  if InRange sec ∧ InRange nsec then
    wall (wrap64 (sec + nsec / 1000000000 + 62135596800) * 1000000000 + nsec % 1000000000)
  else otherFromUnix sec nsec)
def fromMilli (msec : Int) : TIME := hide (
  if InRange msec then wall (msec * 1000000 + 62135596800000000000) else otherFromMilli msec)
end Vergo.Time
