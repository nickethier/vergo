package loop_test

import (
	"github.com/nickethier/vergo/internal/loop"
	"testing"
)

func num(n string) *loop.Expr   { return &loop.Expr{Kind: "const", Type: "int", Value: n} }
func index(k string) *loop.Expr { return &loop.Expr{Kind: k, Type: "int"} }
func arith(op string, x, y *loop.Expr) *loop.Expr {
	return &loop.Expr{Kind: op, Type: "int", X: x, Y: y}
}
func cmp(op string, x, y *loop.Expr) *loop.Expr {
	return &loop.Expr{Kind: op, Type: "bool", X: x, Y: y}
}
func ret(x *loop.Expr) *loop.Node     { return &loop.Node{Kind: "return", A: x} }
func next(x, y *loop.Expr) *loop.Node { return &loop.Node{Kind: "next", A: x, B: y} }
func branch(c *loop.Expr, a, b *loop.Node) *loop.Node {
	return &loop.Node{Kind: "branch", Cond: c, Yes: a, No: b}
}
func program(step *loop.Node) *loop.Program {
	return &loop.Program{Version: 1, Bits: 64, Init: [2]*loop.Expr{num("0"), index("len")}, Step: step}
}

func TestMalformed(t *testing.T) {
	good := func() *loop.Program { return program(ret(index("lo"))) }
	badVersion, badWidth, init, reversed := good(), good(), good(), good()
	badVersion.Version++
	badWidth.Bits = 16
	init.Init[0] = num("1")
	reversed.Init[0], reversed.Init[1] = reversed.Init[1], reversed.Init[0]
	zero := num("0")
	key := &loop.Expr{Kind: "key", Type: "uint64"}
	c := cmp("<", zero, num("1"))
	cycle := branch(c, nil, ret(zero))
	cycle.Yes = cycle
	cyclicExpr := arith("+", zero, nil)
	cyclicExpr.Y = cyclicExpr
	huge := zero
	for range 20 {
		huge = arith("+", huge, huge)
	}
	badConst := program(ret(num("2147483648")))
	badConst.Bits = 32
	for name, p := range map[string]*loop.Program{
		"nil": nil, "version": badVersion, "width": badWidth, "init": init, "reversed": reversed,
		"missing step": program(nil), "unknown": program(&loop.Node{Kind: "break"}),
		"missing operand":       program(ret(arith("-", zero, nil))),
		"extra operand":         program(ret(arith("hi", zero, nil))),
		"constant leading zero": program(ret(num("01"))), "negative": program(ret(num("-1"))),
		"int32 overflow": badConst, "int64 overflow": program(ret(num("9223372036854775808"))),
		"extra literal":    program(ret(&loop.Expr{Type: "int", Kind: "lo", Value: "0"})),
		"bad division":     program(ret(arith("/", zero, zero))),
		"variable divisor": program(ret(arith("/", zero, index("len")))),
		"mixed types":      program(branch(cmp("<", key, zero), ret(zero), ret(zero))),
		"bool comparison":  program(branch(cmp("==", c, c), ret(zero), ret(zero))),
		"read key":         program(branch(cmp("<", &loop.Expr{Kind: "read", Type: "uint64", X: key}, key), ret(zero), ret(zero))),
		"next":             program(next(zero, nil)), "return key": program(ret(key)),
		"bad dead branch": program(branch(c, ret(zero), ret(key))),
		"condition":       program(branch(zero, ret(zero), ret(zero))),
		"extra field":     program(&loop.Node{Kind: "return", A: zero, B: zero}),
		"node cycle":      program(cycle), "expression cycle": program(ret(cyclicExpr)),
		"expanded DAG": program(ret(huge)),
	} {
		t.Run(name, func(t *testing.T) {
			if err := loop.Validate(p); err == nil {
				t.Fatal("accepted malformed loop")
			}
			if _, err := loop.Eval(p, nil, 0); err == nil {
				t.Fatal("evaluated malformed loop")
			}
		})
	}
}
