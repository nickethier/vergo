// Package spec holds one small probe per Go language feature. The probes are
// scanned by TestLanguageCoverage, which checks each expected outcome and
// regenerates docs/language-coverage.md.
package spec

import (
	"errors"
	"fmt"
	"math"
	"unsafe"
)

// type.bool, type.int

func BoolNot(b bool) bool                          { return !b }
func IntWidths(a int8, b uint32, c uintptr) uint64 { return uint64(a) + uint64(b) + uint64(c) }

// type.float, type.complex

func FloatAdd(a, b float64) float64 { return a + b }
func Float32Arg(a float32) bool     { return a > 0 }
func FloatConst(a float64) float64 {
	if a == 0.1 {
		return -a
	}
	return 1.5
}
func FloatBits(a float64) uint64            { return math.Float64bits(a) }
func FloatConversion(a int) float64         { return float64(a) }
func FloatToInt(a float64) int              { return int(a) }
func FloatSumBits(a, b float64) uint64      { return math.Float64bits(a + b) }
func ComplexAdd(a, b complex128) complex128 { return a + b }

// type.string

func StringIndex(s string, i int) byte { return s[i] }
func StringConcat(a, b string) string  { return a + b }
func StringLoopCarried(s string) string {
	out := ""
	for i := 0; i < len(s); i++ {
		out += s[i : i+1]
	}
	return out
}

// type.array

func ArrayIndex(a [4]uint64, i int) uint64 { return a[i] }
func ArrayOfBool(a [4]bool, i int) bool    { return a[i] }
func ArrayText(b byte) string {
	var pair [2]byte
	pair[0], pair[1] = b, '.'
	return string(pair[:])
}

// type.slice

func SliceIndex(s []uint64, i int) uint64        { return s[i] }
func SliceOfString(s []string, i int) string     { return s[i] }
func SliceOfBool(s []bool, i int) bool           { return s[i] }
func SliceOfStruct(s []Point, i int) int64       { return s[i].X }
func SliceOfSlice(s [][]uint64, i int) int       { return len(s[i]) }
func SliceOfStringStore(s []string)              { s[0] = "" }
func SliceOfStringResult(s []string) []string    { return s }
func SliceUnsignedIndex(s []bool, i uint64) bool { return s[i] }
func SliceMake(n int) []string                   { return make([]string, n) }
func SliceLiteral(a, b string) []string          { return []string{a, b} }
func SliceNil(s []string) bool                   { return s == nil }
func SliceMakeStore(n int) []int {
	s := make([]int, 1)
	s[0] = n
	return s
}

// type.struct

type Point struct{ X, Y int64 }

func StructField(p Point) int64 { return p.X + p.Y }

type Holder struct{ S []uint64 }

func StructSliceField(h Holder) int { return len(h.S) }

type Ring struct {
	Name  string
	Cells [4]int32
	View  []int32
}

func StructStringField(r Ring) bool        { return r.Name == "" }
func StructArrayField(r Ring, i int) int32 { return r.Cells[i] }
func (r *Ring) SharedArray(x int32)        { r.Cells[0] = x }

// type.pointer

type Cell struct{ N uint64 }

func PointerFields(a, b *Cell) bool {
	if a == nil || b == nil {
		return false
	}
	a.N++
	return a == b
}

func PointerMethod(c *Counter) uint64 {
	if c == nil {
		return 0
	}
	return c.Inc()
}

func PointerNew(n uint64) *Cell { return &Cell{N: n} }

func PointerError(n uint64) (*Cell, error) {
	if n == 0 {
		return nil, errors.New("zero")
	}
	return &Cell{N: n}, nil
}

func PointerNil(n uint64) *Cell {
	if n == 0 {
		return nil
	}
	return &Cell{N: n}
}

func PointerCell(p *uint64) uint64 { return *p }

func PointerOptional(p *string) *string {
	if p == nil {
		other := "none"
		return &other
	}
	return p
}

func PointerLoop(cells []Cell, n uint64) *Cell {
	for i := range cells {
		if cells[i].N == n {
			return &cells[i]
		}
	}
	return nil
}

func PointerWrite(p *uint64) { *p = 1 }

func PointerSlice(p *[]uint64) int { return len(*p) }

var sink *uint64

func PointerEscape(p *uint64) { sink = p }

// type.map

func MapBoolKeyed(m map[bool]uint64, k bool) (uint64, bool) {
	n, ok := m[k]
	return n, ok
}

func MapLookup(m map[int]bool, k int) bool {
	_, ok := m[k]
	return ok
}
func MapPassed(k int) bool           { return MapLookup(map[int]bool{k: true}, 2) }
func MapStore(m map[int]bool, k int) { m[k] = true }
func MapNil(m map[int]bool) bool     { return m == nil }
func MapLocal(k int) int {
	m := map[int]int{}
	m[k] = 1
	return m[k]
}
func MapResult() map[int]int { return map[int]int{1: 2} }

// type.interface, func.interface_call, type.error

type Shape interface{ Area() int64 }
type Square struct{ S int64 }
type Rect struct{ W, H int64 }

func (s Square) Area() int64 { return s.S * s.S }
func (r Rect) Area() int64   { return r.W * r.H }

func ClosedInterface(n int64, square bool) int64 {
	var s Shape = Rect{n, 2}
	if square {
		s = Square{n}
	}
	return s.Area()
}

func InterfaceEqual(n int64) bool {
	var s Shape = Square{n}
	return s == s
}

// LentInterface passes its own struct as an interface.
func LentInterface(n uint64) uint64 {
	c := Counter{N: n}
	bump(&c)
	return c.N
}

func bump(i interface{ Inc() uint64 }) { i.Inc() }

func OpenInterface(s Shape) int64 { return s.Area() }

// token has an unexported method, so only this package has types for it.
type token interface {
	width() int
}
type word struct{ text string }
type space struct{}

func (w word) width() int { return len(w.text) }
func (space) width() int  { return 1 }

func SealedInterface(t token) int { return t.width() }

// TypeSwitch also looks for Shape, an interface that types of any package match.
func TypeSwitch(v any) int {
	switch x := v.(type) {
	case nil:
		return -1
	case string:
		return len(x)
	case Shape:
		return 1
	}
	return 0
}

func TypeAssertion(v any) (int64, bool) { n, ok := v.(int64); return n, ok }

func InterfaceNil(s Shape) bool { return s == nil }

func InterfaceSame(a, b any) bool { return a == b }

func ErrorResult(x uint64) (uint64, error) {
	if x == 0 {
		return 0, errors.New("zero")
	}
	return x, nil
}

func ErrorOnly(x uint64) error {
	_, err := ErrorResult(x)
	return err
}

func ErrorSlice(xs []uint64) (uint64, error) {
	if len(xs) == 0 {
		return 0, errors.New("empty")
	}
	return xs[0], nil
}

func ErrorLoop(xs []uint64) error {
	for _, x := range xs {
		if x == 0 {
			return errors.New("zero")
		}
	}
	return nil
}

var errZero = errors.New("zero")

func ErrorSentinel(x uint64) error {
	if x == 0 {
		return errZero
	}
	return nil
}

func ErrorFormat(x uint64) error { return fmt.Errorf("bad value %d", x) }

// Formatting a verbose value would run code that changes a variable.
type verbose uint64

var printed int

func (v verbose) String() string { printed++; return "verbose" }

func ErrorFormatMethod(x uint64) error { return fmt.Errorf("bad value %v", verbose(x)) }

// Any function of the package could have changed errLast.
var errLast = errors.New("last")

func ErrorVariable() error { return errLast }
func ErrorReplace()        { errLast = nil }

func ErrorNil(x uint64) bool        { return ErrorOnly(x) == nil }
func ErrorEqual(x, y uint64) bool   { return ErrorOnly(x) == ErrorOnly(y) }
func ErrorFlag(err error) bool      { return err != nil }
func ErrorMessage(err error) string { return err.Error() }

func ErrorIs(err error) bool            { return errors.Is(err, errZero) }
func ErrorVariableEqual(err error) bool { return err == errZero }

type codeError struct{ code uint64 }

func (codeError) Error() string { return "code" }

func ErrorAs(err error) uint64 {
	var c codeError
	if errors.As(err, &c) {
		return c.code
	}
	return 0
}

func ErrorType(err error) bool { _, ok := err.(codeError); return ok }

type outcome struct{ err error }

func ErrorField(o outcome) bool { return errors.Is(o.err, errZero) }

// type.chan

func ChanParam(c chan int) int { return len(c) }
func ChanMake(n int) int {
	c := make(chan int, n)
	return cap(c)
}

// type.unsafe_pointer

func UnsafePointer(p unsafe.Pointer) uintptr { return uintptr(p) }

type Toggler interface{ Toggle() }
type Bit struct{ On bool }

func (b *Bit) Toggle() { b.On = !b.On }

func InterfaceMutate(on bool) bool {
	b := &Bit{on}
	var t Toggler = b
	t.Toggle()
	return b.On
}

type Filler interface{ Fill(b []byte) int }

func InterfaceFill(f Filler, b []byte) int { return f.Fill(b) }
func InterfaceFillRead(f Filler) byte {
	b := []byte{1}
	f.Fill(b)
	return b[0]
}
