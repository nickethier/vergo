package p

import (
	"errors"
	"fmt"
	"strconv"
)

var ErrA = errors.New("a")

type loud struct{ n *int }

func (l loud) String() string { *l.n++; return "x" }

type quiet int

func (q quiet) String() string { return "q" }

type code int

func (c code) Error() string            { return "code " + strconv.Itoa(int(c)) }
func argsf(f string, args ...any) error { return fmt.Errorf(f, args...) }
func wrap(args ...any) error            { return fmt.Errorf("%w: %v", args...) }
func wrapf(f string, args ...any) error { return fmt.Errorf("%w: %s", ErrA, fmt.Sprintf(f, args...)) }
func val(v any) error                   { return fmt.Errorf("bad %v", v) }
func typ(v any) error                   { return fmt.Errorf("bad %T", v) }
func anyw(v any) error                  { return fmt.Errorf("bad %w", v) }

func Loud1(n int) int     { x := n; val(loud{&x}); return x }
func Loud2(n int) int     { x := n; argsf("%v", loud{&x}); return x }
func Loud3(n int) int     { x := n; typ(loud{&x}); return x }
func Loud4(n int) int     { x := n; fmt.Errorf("%T", loud{&x}); return x }
func Loud5(n int) int     { x := n; fmt.Errorf("%T", loud{&x}, loud{&x}); return x }
func Loud6(n int) int     { x := n; fmt.Errorf("%T%%%v", 1, loud{&x}); return x }
func WrapList(n int) bool { return errors.Is(wrap(ErrA, n), ErrA) }
func WrapF(n int) bool    { return errors.Is(wrapf("%d", n), ErrA) }
func ArgsW(n int) bool    { return errors.Is(argsf("%w", ErrA), ErrA) }
func AnyW(n int) bool     { return errors.Is(anyw(ErrA), ErrA) }
func AnyV(n int) bool     { return errors.Is(val(ErrA), ErrA) }
func AnyT(n int) bool     { return typ(code(n)) != nil && val(quiet(n)) != nil }
func parse(v any) (int, error) {
	switch v := v.(type) {
	case int:
		return v, nil
	case quiet:
		return int(v) + 1, nil
	}
	return 0, fmt.Errorf("%T is no number", v)
}
func Parse(n int, k int) (int, bool) {
	var v any
	switch k % 4 {
	case 0:
		v = n
	case 1:
		v = quiet(n)
	case 2:
		v = code(n)
	}
	r, err := parse(v)
	return r, err != nil
}
func Many(n int) (int, bool) {
	args := []any{n, "x"}
	if n > 3 {
		args = append(args, quiet(n))
	}
	return len(args), argsf("%d %s", args...) != nil
}
func Order(n int) bool { return argsf("%d", 10/n) != nil }
func Shared(n int) int { a := []int{n}; argsf("%v", a); a[0]++; return a[0] }
