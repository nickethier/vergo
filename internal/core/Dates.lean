/- Short definitions of the functions of package time that use the calendar. They
   count days since 1 March of the year -292277022400, as Go does. For a time zone
   other than UTC, they panic like the model of Go's source, see time_zones.go.
   TestTimeSource proves that each definition equals that model. -/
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

/-- Seconds since the first of these days. -/
def seconds (t : TIME) : Int := hide ((second t + 9223371966606163200) % 18446744073709551616)
def dayNumber (t : TIME) : Int := seconds t / 86400
def clockOf (t : TIME) : Int := seconds t % 86400

/-- The result of a function that needs the offset of the time zone. -/
def inUTC {α : Type} (t : TIME) (x : α) : Vergo.Outcome α :=
  if t.«f_loc» = 0 ∨ t.«f_loc» = 1 then .done x else .panic
def date (t : TIME) : Vergo.Outcome (Int × Int × Int) :=
  inUTC t (yearOf (dayNumber t), monthOf (dayNumber t), dayOf (dayNumber t))
def year (t : TIME) : Vergo.Outcome Int := inUTC t (yearOf (dayNumber t))
def month (t : TIME) : Vergo.Outcome Int := inUTC t (monthOf (dayNumber t))
def day (t : TIME) : Vergo.Outcome Int := inUTC t (dayOf (dayNumber t))
def yearDay (t : TIME) : Vergo.Outcome Int := inUTC t (yearDayOf (dayNumber t))
def weekday (t : TIME) : Vergo.Outcome Int := inUTC t ((dayNumber t + 3) % 7)
def clock (t : TIME) : Vergo.Outcome (Int × Int × Int) :=
  inUTC t (clockOf t / 3600, clockOf t % 3600 / 60, clockOf t % 60)
def hour (t : TIME) : Vergo.Outcome Int := inUTC t (clockOf t / 3600)
def minute (t : TIME) : Vergo.Outcome Int := inUTC t (clockOf t % 3600 / 60)
def secondOf (t : TIME) : Vergo.Outcome Int := inUTC t (clockOf t % 60)
def inZone (t : TIME) (loc : BitVec 64) : Vergo.Outcome TIME :=
  if loc = 0 then .panic else .done (moved t (if loc = 1 then 0 else loc))

opaque otherDate (y m d h min s ns : Int) : TIME
def utcDate (y m d h min s ns : Int) : TIME := zoned (hide (
  if InRange y ∧ InRange m ∧ InRange d ∧ InRange h ∧ InRange min ∧ InRange s ∧ InRange ns then
    wall (wrap64 (dateSeconds y m d h min s ns - 9223371966606163200) * 1000000000 + ns % 1000000000)
  else otherDate y m d h min s ns)) 0
def makeDate (y m d h min s ns : Int) (loc : BitVec 64) : Vergo.Outcome TIME :=
  if loc = 1 then .done (utcDate y m d h min s ns) else .panic
def addDate (t : TIME) (y m d : Int) : Vergo.Outcome TIME :=
  inUTC t (utcDate (wrap64 (yearOf (dayNumber t) + y)) (wrap64 (monthOf (dayNumber t) + m)) (wrap64 (dayOf (dayNumber t) + d))
    (clockOf t / 3600) (clockOf t % 3600 / 60) (clockOf t % 60) (nano t))
end Vergo.Time
