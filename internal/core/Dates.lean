/- Short definitions of the functions of package time that use the calendar. They
   count days since 1 March of the year -292277022400, as Go does. The offset of a
   time zone other than UTC is an unknown number, see Zones.lean. TestTimeSource
   proves that each definition equals the model of Go's source. -/
namespace Vergo.Time
/-- The number of the day before the first day of month `m`. -/
def first (y m : Int) : Int := hide (
  (146097 * ((y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 / 100)) % 18446744073709551616 / 4
    + 1461 * ((y - (if m < 3 then 1 else 0) + 292277022400) % 18446744073709551616 % 100) / 4
    + (979 * (if m < 3 then m + 12 else m) - 2919) / 32 - 1)
def century (d : Int) : Int := (4 * d + 3) / 146097
def rest (d : Int) : Int := 4 * ((4 * d + 3) % 146097 / 4) + 3
/-- The day of a year that starts in March. -/
def marchDay (d : Int) : Int := rest d % 1461 / 4
def yearOf (d : Int) : Int := hide (century d * 100 - 292277022400 + rest d / 1461 + (if 306 ≤ marchDay d then 1 else 0))
def monthOf (d : Int) : Int := hide ((2141 * marchDay d + 197913) / 65536 - (if 306 ≤ marchDay d then 12 else 0))
def dayOf (d : Int) : Int := hide ((2141 * marchDay d + 197913) % 65536 / 2141 + 1)
/-- The first of these days is in a leap year, whose January is out of range. -/
def yearDayOf (d : Int) : Int := if d < 306 then d + 61 else d - first (yearOf d) 1
/-- Seconds since the first day. Each step carries into the next larger unit. -/
def dateSeconds (y m d h min s ns : Int) : Int :=
  let m' := wrap64 (m - 1)
  let s' := wrap64 (s + ns / 1000000000)
  let min' := wrap64 (min + s' / 60)
  let h' := wrap64 (h + min' / 60)
  (first (wrap64 (y + m' / 12)) (m' % 12 + 1) + wrap64 (d + h' / 24)) % 18446744073709551616 * 86400
    + h' % 24 * 3600 + min' % 60 * 60 + s' % 60

/-- The seconds since 1970, which package time asks a time zone about. -/
def moment (t : TIME) : Int := wrap64 (second t - 62135596800)
def offsetAt (loc : BitVec 64) (sec : Int) : Int := if loc = 0 ∨ loc = 1 then 0 else Vergo.zoneOffset loc sec
def offset (t : TIME) : Int := offsetAt t.«f_loc» (moment t)

/-- Seconds since the first of these days, on a clock that is `o` seconds ahead of UTC. -/
def seconds (t : TIME) (o : Int) : Int := hide ((second t + o + 9223371966606163200) % 18446744073709551616)
def dayNumber (t : TIME) (o : Int) : Int := seconds t o / 86400
def clockOf (t : TIME) (o : Int) : Int := seconds t o % 86400

def date (t : TIME) : Int × Int × Int :=
  (yearOf (dayNumber t (offset t)), monthOf (dayNumber t (offset t)), dayOf (dayNumber t (offset t)))
def year (t : TIME) : Int := yearOf (dayNumber t (offset t))
def month (t : TIME) : Int := monthOf (dayNumber t (offset t))
def day (t : TIME) : Int := dayOf (dayNumber t (offset t))
def yearDay (t : TIME) : Int := yearDayOf (dayNumber t (offset t))
def weekday (t : TIME) : Int := (dayNumber t (offset t) + 3) % 7
def clock (t : TIME) : Int × Int × Int :=
  (clockOf t (offset t) / 3600, clockOf t (offset t) % 3600 / 60, clockOf t (offset t) % 60)
def hour (t : TIME) : Int := clockOf t (offset t) / 3600
def minute (t : TIME) : Int := clockOf t (offset t) % 3600 / 60
def secondOf (t : TIME) : Int := clockOf t (offset t) % 60
/-- What a rule with loops uses about these. -/
theorem date_parts (t : TIME) : date t = (year t, month t, day t) := rfl
theorem clock_parts (t : TIME) : clock t = (hour t, minute t, secondOf t) := rfl
theorem clock_ranges (t : TIME) : (0 ≤ hour t ∧ hour t < 24) ∧ (0 ≤ minute t ∧ minute t < 60) ∧
    (0 ≤ secondOf t ∧ secondOf t < 60) ∧ 0 ≤ weekday t ∧ weekday t < 7 := by
  unfold hour minute secondOf weekday clockOf; omega
theorem date_ranges (t : TIME) : (1 ≤ month t ∧ month t ≤ 12) ∧ 1 ≤ day t ∧ day t ≤ 31 := by
  have h : 0 ≤ dayNumber t (offset t) := by unfold dayNumber seconds; rw [hide_eq]; omega
  unfold month day monthOf dayOf marchDay rest; rw [hide_eq, hide_eq]; omega
def inZone (t : TIME) (loc : BitVec 64) : Vergo.Outcome TIME :=
  if loc = 0 then .panic else .done (moved t (if loc = 1 then 0 else loc))

opaque otherDate (y m d h min s ns : Int) : TIME
def utcDate (y m d h min s ns : Int) : TIME := zoned (hide (
  if InRange y ∧ InRange m ∧ InRange d ∧ InRange h ∧ InRange min ∧ InRange s ∧ InRange ns then
    wall (wrap64 (dateSeconds y m d h min s ns - 9223371966606163200) * 1000000000 + ns % 1000000000)
  else otherDate y m d h min s ns)) 0
/-- A date in the time zone `loc`, which is not UTC. -/
def zoneDate (y m d h min s ns : Int) (loc : BitVec 64) : TIME := zoned (hide (
  if InRange y ∧ InRange m ∧ InRange d ∧ InRange h ∧ InRange min ∧ InRange s ∧ InRange ns then
    wall (wrap64 (dateSeconds y m d h min s ns - 9223371966606163200
      - Vergo.zoneShift loc (wrap64 (dateSeconds y m d h min s ns - 9223372028741760000))) * 1000000000 + ns % 1000000000)
  else otherDate y m d h min s ns)) loc
def makeDate (y m d h min s ns : Int) (loc : BitVec 64) : Vergo.Outcome TIME :=
  if loc = 0 then .panic
  else if loc = 1 then .done (utcDate y m d h min s ns)
  else .done (zoneDate y m d h min s ns loc)
def addDate (t : TIME) (y m d : Int) : Vergo.Outcome TIME :=
  makeDate (wrap64 (yearOf (dayNumber t (offset t)) + y)) (wrap64 (monthOf (dayNumber t (offset t)) + m)) (wrap64 (dayOf (dayNumber t (offset t)) + d))
    (clockOf t (offset t) / 3600) (clockOf t (offset t) % 3600 / 60) (clockOf t (offset t) % 60) (nano t)
    (if t.«f_loc» = 0 then 1 else t.«f_loc»)
end Vergo.Time
