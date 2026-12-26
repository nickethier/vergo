package spec

// expr.int_arith

func IntArith(a, b int64) int64 {
	if b == 0 {
		return 0
	}
	return (a+b)*(a-b)/b%7 ^ (a & b) | (a &^ b) ^ (a << 3) ^ (a >> 2)
}

// expr.conversion

func IntConversion(x int16) uint8      { return uint8(x) }
func StringConversion(b []byte) string { return string(b) }
func IntToString(r rune) string        { return string(r) }
func StringToRunes(s string) []rune    { return []rune(s) }
func RunesToString(r []rune) string    { return string(r) }

type label string

func IntToLabel(r rune) label { return label(r) }

// builtin.min_max, builtin.len

func MinMax(a, b, c int) int { return min(a, b) + max(b, c) }
func Len(s []uint64) int     { return len(s) }

// builtin.append_copy, builtin.cap

func Grow(x []uint64) []uint64 {
	y := make([]uint64, len(x))
	copy(y, x)
	return append(y, x...)
}
func CapacitySpare(x []uint64) []uint64  { return x[len(x):cap(x)] }
func Capacity(x []uint64) int            { return cap(x) }
func AppendArgument(x []uint64) []uint64 { return append(x, x...) }
func AppendEscape(x []uint64) []uint64   { return append(x[:0], x...) }
func AppendLoop(xs []string) []string {
	var out []string
	for _, x := range xs {
		if x != "" {
			out = append(out, x)
		}
	}
	return out
}
func AppendTwice(n int) ([]int, []int) {
	s := make([]int, n)
	return append(s, 1), append(s, 2)
}

// builtin.clear, builtin.delete

func ClearSlice(x []uint64)               { clear(x) }
func DeleteKey(m map[bool]uint64, k bool) { delete(m, k) }

// builtin.new

func NewRecord(x uint64) uint64 {
	p := new(Cell)
	p.N = x
	return p.N
}
func New(x uint64) uint64 {
	p := new(uint64)
	*p = x
	return *p
}

// expr.slice

func Slice3(x []uint64) []uint64    { return x[0:1:1] }
func StringSlice(s string) string   { return s[1:2] }
func SliceTail(s []string) []string { return s[1:] }
func SliceHead(s []string) []string { return s[:1] }

// builtin.print, builtin.complex

func Print(x int) { println(x) }
func Real(x int64) int64 {
	c := complex(float64(x), 0)
	return int64(real(c))
}

// expr.composite_literal

func Literal(x int64) int64 {
	p := Point{X: x, Y: 1}
	return p.X + p.Y
}

// decl.global, decl.const

var counter uint64

func GlobalRead() uint64   { return counter }
func GlobalWrite(x uint64) { counter = x }

var weekend = [7]bool{0: true, 6: true}

func GlobalTable(day int) bool { return weekend[day] }

var sizes = [4]uint8{1, 2, 4, 8}

func GlobalTableRead(i int) uint8 { return sizes[i&3] }
func GlobalTableWrite(i int)      { sizes[i&3] = 0 }

var (
	retries = 5
	plans   = map[string]int{"free": 10, "pro": 100}
	days    = []string{"Mon", "Tue"}
	origin  = Point{X: 1}
	scores  = map[string]int{}
	version string // a linker flag can set it
)

func GlobalConstant(n int) bool             { return n < retries }
func GlobalMap(plan string) (int, bool)     { n, ok := plans[plan]; return n, ok }
func GlobalSlice(i int) string              { return days[i] }
func GlobalStruct(x int64) int64            { return origin.X + x }
func GlobalMapRead(name string) int         { return scores[name] }
func GlobalMapWrite(name string, score int) { scores[name] = score }
func GlobalUnset() string                   { return version }

const limit = 10

func ConstRead(x uint64) uint64 { return x + limit }
