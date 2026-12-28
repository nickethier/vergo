namespace Vergo

/- What a time zone says about a moment. The functions are opaque, so a proof can
   use only that the same zone gives the same answer for the same moment. `loc` is
   the address of the zone, and `sec` counts seconds since 1970. -/
opaque anyOffset (loc : BitVec 64) (sec : Int) : Int
opaque anyShift (loc : BitVec 64) (sec : Int) : Int

/-- The offset of the zone at this moment, in seconds. -/
def zoneOffset (loc : BitVec 64) (sec : Int) : Int := (BitVec.ofInt 64 (anyOffset loc sec)).toInt
/-- What time.Date takes off to get from a date in the zone to the moment. -/
def zoneShift (loc : BitVec 64) (sec : Int) : Int := (BitVec.ofInt 64 (anyShift loc sec)).toInt

end Vergo
