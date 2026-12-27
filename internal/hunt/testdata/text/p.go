package x

import (
	"cmp"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode/utf8"
)

// From a.

func CutLongA(s string) (string, string, bool) { return strings.Cut(s, "ab") }

func SplitAAA(s string) []string { return strings.Split(s, "aa") }

func RepEmptyA(s string) string { return strings.ReplaceAll(s, "", "-") }

func RepN0A(s string, n int) string { return strings.Replace(s, "a", "xy", n%4) }

func MaxSA(a, b string) string { return max(a, "\xff", b) }

// From b.

func RangeChangeB(s string) (n int) {
	for i, r := range s {
		s = s[1:]
		n += len(s)*i + int(r)
	}
	return
}

func DecLastB(s string) (rune, int) { return utf8.DecodeLastRuneInString(s) }

func MapDropB(s string) string {
	return strings.Map(func(r rune) rune {
		if r == 'a' {
			return -1
		}
		if r == 'b' {
			return 0xD800
		}
		return r
	}, s)
}

func TrimFB(s string) string {
	return strings.TrimFunc(s, func(r rune) bool { return r == 0xFFFD || r == 'a' })
}

func BuildResetB(s string) (string, int) {
	var b strings.Builder
	b.WriteString(s)
	t := b.String()
	b.Reset()
	b.WriteString("q")
	return t + b.String(), b.Len()
}

func RevRunesB(s string) string {
	r := []rune(s)
	for i, j := 0, len(r)-1; i < j; i, j = i+1, j-1 {
		r[i], r[j] = r[j], r[i]
	}
	return string(r)
}

// From c.

func DivM164C(a int64) (int64, int64) { return a / -1, a % -1 }

func Shl8SC(a int8, n int8) int8 { return a << n }

func ShWC(a uint16, n int64) uint16 { return a<<n | a>>(16-n) }

func Conv2C(a int64) (int32, uint32, int, uint) { return int32(a), uint32(a), int(a), uint(a) }

func WordSizeC(a uint) uint { return ^uint(0)>>32&1 + a }

func Rot8C(x uint8, k int) uint8 { return bits.RotateLeft8(x, k) }

func OpAssignC(a int8, b uint8) int8 { a <<= b & 9; a -= 100; a *= 3; a++; return a }

// From e.

type PE struct {
	K int8
	V int
}

func SBeforeE(xs []int) int {
	ys := slices.Clone(xs)
	if len(ys) == 0 {
		return 0
	}
	a := ys[0]
	slices.Sort(ys)
	return a - ys[0]
}

func SStab2E(xs []PE) []PE {
	ys := slices.Clone(xs)
	sort.SliceStable(ys, func(i, j int) bool { return ys[i].K > ys[j].K })
	return ys
}

func BSFE(xs []PE, k int8) (int, bool) {
	return slices.BinarySearchFunc(xs, k, func(p PE, k int8) int { return int(p.K) - int(k) })
}

func IsSortedFE(xs []float64) bool { return slices.IsSorted(xs) }

// From f.

type PF struct {
	K int8
	V int
}

func MxFF(a []PF) PF { return slices.MaxFunc(a, func(a, b PF) int { return cmp.Compare(a.K, b.K) }) }

func EqFF(a, b []float64) (bool, int) { return slices.Equal(a, b), slices.Compare(a, b) }

func OrCF(a, b PF) int { return cmp.Or(cmp.Compare(a.K, b.K), cmp.Compare(b.V, a.V)) }

func MapGetF(xs []string, k string) (int, bool) {
	m := map[string]int{}
	for i, x := range xs {
		m[x] += i + 1
	}
	v, ok := m[k]
	return v, ok
}

// From g.

type LvlG int8

func (l LvlG) String() string { return "L" + strconv.Itoa(int(l)) }

type VErrG struct{ N int }

func (e VErrG) Error() string { return "v" }

type PErrG struct{ N int }

func (e *PErrG) Error() string { return "p" }

type WErrG struct{ Err error }

func (e WErrG) Error() string { return "w" }

func (e WErrG) Unwrap() error { return e.Err }

var ErrAG = errors.New("a")

func FpcG(a int) string { return fmt.Sprintf("%%%d%%%%", a) }

func FlG(a int8) string { return fmt.Sprintf("%d", LvlG(a)) }

func FprintOG(n int) string {
	var b strings.Builder
	b.WriteString("ab")
	fmt.Fprintf(&b, "%d %s", b.Len(), b.String())
	return b.String()
}

func PU16G(s string) (uint64, bool, bool) {
	n, err := strconv.ParseUint(s, 16, 0)
	return n, errors.Is(err, strconv.ErrRange), errors.Is(err, strconv.ErrSyntax)
}

func pick3G(n int) error {
	switch n & 7 {
	case 0:
		return nil
	case 1:
		return VErrG{n}
	case 2:
		return WErrG{VErrG{n + 1}}
	case 3:
		return WErrG{}
	case 4:
		return fmt.Errorf("q %w", WErrG{&PErrG{n}})
	case 5:
		return &PErrG{n}
	}
	return ErrAG
}

func E6G(n int) (bool, bool) { e := pick3G(n); _, a := e.(VErrG); _, b := e.(*PErrG); return a, b }

func E19G(n int) bool {
	var p *PErrG
	var e error = p
	if n > 0 {
		e = nil
	}
	return e == nil
}

// From e2.

type VE2 struct{ N int }

type TE2 struct{ S string }

type WE2 struct {
	Op  string
	Err error
}

func (VE2) Error() string { return "v" }

func (*TE2) Error() string { return "t" }

func (w WE2) Error() string { return w.Op }

func (w WE2) Unwrap() error { return w.Err }

var ErrAE2 = errors.New("a")

var ErrBE2 = fmt.Errorf("b")

var ErrCE2 = fmt.Errorf("c %w", ErrAE2)

var ErrDE2 = ErrCE2

func p1E2(n int) error {
	switch n & 7 {
	case 1:
		return ErrAE2
	case 2:
		return ErrBE2
	case 3:
		return ErrCE2
	case 4:
		return ErrDE2
	case 5:
		return io.EOF
	case 6:
		return fmt.Errorf("%w", ErrCE2)
	}
	return nil
}

func p2E2(n int) error {
	switch n & 7 {
	case 1:
		return VE2{n}
	case 2:
		return &TE2{"x"}
	case 3:
		return fmt.Errorf("w %w", VE2{n + 1})
	case 4:
		return fmt.Errorf("w %w", &TE2{"yz"})
	case 5:
		return ErrAE2
	case 6:
		return fmt.Errorf("w %w", ErrAE2)
	}
	return nil
}

func p3E2(n int) error {
	switch n & 3 {
	case 1:
		return WE2{"a", p2E2(n >> 2)}
	case 2:
		return fmt.Errorf("k %w", WE2{"b", p2E2(n >> 2)})
	case 3:
		return p2E2(n >> 2)
	}
	return nil
}

func A4E2(n int) (int, bool) {
	var v VE2
	ok := errors.As(p2E2(n), &v)
	ok2 := errors.As(p2E2(n+1), &v)
	return v.N, ok != ok2
}

func A12E2(n int) (bool, bool) {
	e := p1E2(n)
	if e != nil {
		e = fmt.Errorf("x %v %w", 5, e)
	}
	return errors.Is(e, ErrAE2), e == ErrAE2
}

func A13E2(n int) bool {
	e := p1E2(n)
	if e != nil {
		e = fmt.Errorf("x %v", e)
	}
	return errors.Is(e, ErrAE2)
}

func A24E2(n int) (int, bool) { v, ok := errors.AsType[VE2](p3E2(n)); return v.N, ok }

// From fl.

func Z1Fl(x, y float64) bool { return x == y && 1/x != 1/y }

func b2Fl(b bool) int {
	if b {
		return 1
	}
	return 0
}

func I10Fl(x float64) (uint16, int16) {
	if x > -1 && x < 30000 {
		return uint16(x), int16(-x)
	}
	return 1, 1
}

func I13Fl(x uint64) uint64 {
	f := float64(x)
	if f < 18446744073709551616.0 {
		return uint64(f)
	}
	return 7
}

func R4Fl(x, y, z float64) int {
	return b2Fl((x+y)+z == x+(y+z)) + b2Fl(x*y+z > z)*2 + b2Fl(x*(y+z) == x*y+x*z)*4
}

func Lp2Fl(xs []float64) (n int) {
	for i := range xs {
		if i > 0 && !(xs[i-1] <= xs[i]) {
			n++
		}
	}
	return
}

func CondFl(x, y float64, b bool) bool {
	z := x
	if b {
		z = -y
	}
	z *= 2
	return z < x
}

// From s2.

func TrimStateS2(s string) (string, int) {
	n := 0
	t := strings.TrimLeftFunc(s, func(r rune) bool { n++; return n < 3 })
	return t, n
}

func RepNegS2(s string, n int8) string {
	if n > 3 {
		return s
	}
	return strings.Repeat(s, int(n))
}

func BuildEscS2(s string) (string, string) {
	var b strings.Builder
	b.WriteString(s)
	x := b.String()
	b.WriteString(x)
	b.WriteString(b.String())
	return x, b.String()
}

// From s3.

type PS3 struct {
	K int8
	V int
	S string
}

type PFS3 struct {
	F float64
	V int
}

func Multi2S3(xs []PS3) []PS3 {
	ys := slices.Clone(xs)
	sort.SliceStable(ys, func(i, j int) bool {
		if ys[i].K != ys[j].K {
			return ys[i].K < ys[j].K
		}
		return ys[i].S > ys[j].S
	})
	return ys
}

func FlS3(xs []PFS3) []int {
	ys := slices.Clone(xs)
	sort.SliceStable(ys, func(i, j int) bool { return ys[i].V < ys[j].V })
	var o []int
	for _, y := range ys {
		o = append(o, y.V)
	}
	return o
}

func CapK2S3(xs []int, k int) []int {
	ys := slices.Clone(xs)
	k++
	slices.SortStableFunc(ys, func(a, b int) int { return cmp.Compare(a&k, b&k) })
	k = 0
	return append(ys, k)
}

func (p PS3) less(q PS3) int { return cmp.Compare(p.K, q.K) }

func DedupS3(xs []int) []int {
	ys := slices.Clone(xs)
	slices.Sort(ys)
	var o []int
	for i, y := range ys {
		if i == 0 || y != ys[i-1] {
			o = append(o, y)
		}
	}
	return o
}

// From s4.

type ES4 struct {
	K int8
	S string
}

func gs3S4[T any, K cmp.Ordered](xs []T, key func(T) K) []T {
	ys := slices.Clone(xs)
	slices.SortStableFunc(ys, func(a, b T) int { return cmp.Compare(key(b), key(a)) })
	return ys
}

func Gen4S4(xs []ES4) []ES4 {
	return gs3S4(gs3S4(xs, func(e ES4) int8 { return e.K }), func(e ES4) string { return e.S })
}

func InLoopS4(xs []string) string {
	t := ""
	for _, x := range xs {
		p := strings.Split(x, "a")
		slices.Sort(p)
		t += strings.Join(p, "a")
	}
	return t
}

func SwpS4(xs, zs []int) ([]int, []int) {
	a, b := slices.Clone(xs), slices.Clone(zs)
	a, b = b, a
	slices.Sort(a)
	return a, b
}

// From n2.

func AddChainN2(a, b, c, d uint64) (uint64, uint64, uint64) {
	l, k := bits.Add64(a, b, 0)
	h, k := bits.Add64(c, d, k)
	return l, h, k
}

func ShlBN2(a int64, n int8) int64 { return a >> (n + 1) }

func IncsN2(a uint8, b int8) (uint8, int8) { a++; b--; a += 250; b -= 100; return a, b }

// From tm.

func T3Tm(a, b, c, d int64) int64 { t, u := time.Unix(a, b), time.Unix(c, d); return int64(t.Sub(u)) }

func T4Tm(a, b, d int64) (int64, int64) {
	t := time.Unix(a, b).Add(time.Duration(d))
	return t.Unix(), t.UnixNano()
}

func D3Tm(d, m int64) int64 { return int64(time.Duration(d).Truncate(time.Duration(m))) }

// From ar.

type SAr struct {
	N    int
	Name string
	F    float64
}

func LateAr(x byte, i uint8) string { var a [6]byte; p := a[1:4]; a[i%6] = x; return string(p) }

func fillNAr(b []byte, x byte) int {
	if len(b) > 0 {
		b[0] = x
	}
	return len(b)
}

func Fill3Ar(x byte) string {
	var a [6]byte
	k := fillNAr(a[1:], x) + fillNAr(a[2:], x+1)
	return string(a[:]) + strconv.Itoa(k)
}

func RleAr(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); {
		j := i
		for j < len(s) && s[j] == s[i] {
			j++
		}
		b.WriteByte(s[i])
		b.WriteString(strconv.Itoa(j - i))
		i = j
	}
	return b.String()
}

func StabFAr(xs []SAr) []int {
	ys := slices.Clone(xs)
	slices.SortStableFunc(ys, func(a, b SAr) int { return cmp.Compare(a.F, b.F) })
	var o []int
	for _, y := range ys {
		o = append(o, y.N)
	}
	return o
}

// From h1.

func PI0H1(s string) (int64, bool) {
	switch s {
	case "0x_1F", "0b12", "0o17", "017", "0_1", "_1", "-0x80", "0x", "1__2", "+08":
		s += ""
	}
	n, e := strconv.ParseInt(s, 0, 64)
	return n, e == nil
}
