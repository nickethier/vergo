package logic

// N1 vocabulary. Signed words store their two's-complement bit pattern.
const ExtendedVersion = 2
const (
	BV16 Sort = BV64 + 1 + iota
	BV32
	I8
	I16
	I32
	I64
)
const (
	Mul Op = Ite + 1 + iota
	BitAnd
	BitOr
	BitXor
	BitClear
	BitNot
	Shl
	Shr
	Convert
	And
	Or
)

// Bits returns the storage width of a word or zero for a non-word.
func (s Sort) Bits() int {
	switch s {
	case BV8, I8:
		return 8
	case BV16, I16:
		return 16
	case BV32, I32:
		return 32
	case BV64, I64:
		return 64
	}
	return 0
}
func (s Sort) Signed() bool { return s >= I8 && s <= I64 }

func (s Sort) accepts(v uint64) bool {
	if s == Bool {
		return v <= 1
	}
	return s.Bits() != 0 && v>>s.Bits() == 0
}
