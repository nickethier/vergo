package loop_test

import (
	"errors"
	"github.com/nickethier/vergo/internal/loop"
	"testing"
)

func TestCheckedExecution(t *testing.T) {
	lo, hi := index("lo"), index("hi")
	inc := arith("+", lo, num("1"))
	scan := branch(cmp("<", lo, hi), next(inc, hi), ret(lo))
	swap := branch(cmp("<", lo, hi), next(hi, lo), ret(hi))
	read := &loop.Expr{Kind: "read", Type: "uint64", X: lo}
	key := &loop.Expr{Kind: "key", Type: "uint64"}
	access := branch(cmp(">=", read, key), ret(num("1")), ret(num("0")))
	protected := branch(cmp("!=", hi, lo), access, ret(hi))
	max := ^uint64(0)
	for _, tc := range []struct {
		name string
		step *loop.Node
		bits int
		xs   []uint64
		want int
		err  error
	}{
		{"last fuel", scan, 32, []uint64{3, 4, 5}, 3, nil},
		{"swap both", swap, 64, []uint64{9}, 0, nil},
		{"exhaust", next(lo, hi), 64, []uint64{2, 4}, 0, loop.ErrFuel},
		{"no second step", next(hi, lo), 32, nil, 0, loop.ErrFuel},
		{"empty return", protected, 64, nil, 0, nil},
		{"oob", access, 32, nil, 0, loop.ErrInvalid},
		{"unsigned", access, 32, []uint64{max}, 1, nil},
		{"underflow", ret(arith("-", lo, hi)), 64, []uint64{3}, 0, loop.ErrInvalid},
		{"overflow32", ret(arith("+", num("2147483647"), num("1"))), 32, nil, 0, loop.ErrInvalid},
		{"overflow64", ret(arith("+", num("9223372036854775807"), num("1"))), 64, nil, 0, loop.ErrInvalid},
		{"division", ret(arith("/", num("7"), num("2"))), 32, nil, 3, nil},
		{"invalid final update", next(lo, arith("-", lo, num("1"))), 64, nil, 0, loop.ErrInvalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := program(tc.step)
			p.Bits = tc.bits
			got, err := loop.Eval(p, tc.xs, max)
			if got != tc.want || !errors.Is(err, tc.err) {
				t.Fatalf("got (%d,%v), want (%d,%v)", got, err, tc.want, tc.err)
			}
		})
	}
}
