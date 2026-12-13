package words16

type Reading uint16

type Header struct {
	Epoch  uint32
	Backup uint16
	Ready  bool
	Code   Reading
	Stamp  uint64
}

func Project(h Header) Reading {
	return h.Code
}

func Listed(h Header) bool {
	return h.Code == 0 || h.Code == 32768 || h.Code == 65535
}

func Different(h Header) bool {
	return h.Code != 1 && h.Code != 32767
}

func Same(a, b Reading) bool {
	return a == b
}

func Add(a Reading) Reading        { return a + 1 }
func Mask(a Reading) Reading       { return a & 1 }
func Complement(a Reading) Reading { return ^a }
func Minimum(a Reading) Reading    { return min(a, 1) }
func Ordered(a Reading) bool       { return a < 1 }
func ShiftWord(a Reading) Reading  { return a << 1 }
func ShiftCount(a Reading) uint64  { return uint64(1) >> a }
func ConvertIn(a uint32) Reading   { return Reading(a) }
func ConvertOut(a Reading) uint64  { return uint64(a) }
func UnusedMask(a Reading) Reading { _ = a & 1; return a }
