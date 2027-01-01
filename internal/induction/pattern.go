package induction

import "github.com/nickethier/vergo/internal/core"

// The trusted range schemas include the enclosing short-circuit rule and
// the complete typed operation/check trees. A match by function name, or
// by the final expression alone, could miss a write, fault or extra exit.
func pattern(pkg, rule, helper string, bits int, inv Invariant) *core.Program {
	expr := func(op, typ string, args ...*core.Expr) *core.Expr { return &core.Expr{Op: op, Type: typ, Args: args} }
	constant := func(typ, v string) *core.Expr { return &core.Expr{Op: "const", Type: typ, Value: v} }
	slot := func(i int) *core.Expr { return &core.Expr{Op: "slot", Type: "int", ID: i} }
	result := func(e *core.Expr) *core.Node { return &core.Node{Kind: "return", Values: []*core.Expr{e}} }
	advance := func(es ...*core.Expr) *core.Node { return &core.Node{Kind: "next", Values: es} }
	truth := constant("bool", "true")
	isSum := inv == SumSuffix
	element, counter, guard := "string", 0, "=="
	if isSum {
		element, counter, guard = "uint64", 1, "!="
	}
	list := "[]" + element
	xs := expr("arg", list)
	length := expr("len", "int", xs)
	entry := &core.Node{Kind: "branch", Cond: expr(guard, "bool", length, constant("int", "0")), Yes: result(truth)}
	saved := slot(counter + 1)
	index := expr("+", "int", slot(counter), constant("int", "1"))
	load := expr("read", element, xs, index)
	step := &core.Node{Kind: "branch", Checks: []*core.Expr{index}, Cond: expr("<", "bool", index, saved)}
	q := &core.Program{Version: 3, Package: pkg, Function: helper, Bits: bits, Step: step}
	p := &core.Program{Version: 1, Package: pkg, Function: rule, Bits: bits, Inputs: []string{list}, Results: []string{"bool"}, Entry: entry, InlinedLoop: pkg + "." + helper, Callees: []*core.Program{q}}
	start := constant("int", "-1")
	if isSum {
		zero := constant("uint64", "0")
		call := expr("call", element, xs)
		entry.No = result(expr("==", "bool", call, zero))
		entry.No.Checks = []*core.Expr{call}
		q.Inputs = []string{list}
		q.Results = []string{element}
		q.Slots = []string{element, "int", "int"}
		q.Entry = advance(zero, start, length)
		total := expr("slot", element)
		step.Yes = advance(expr("+", element, total, load), index, saved)
		step.Yes.Checks = []*core.Expr{load}
		step.No = result(total)
	} else {
		first := expr("read", element, xs, constant("int", "0"))
		call := expr("call", "bool", xs, first)
		entry.No = result(call)
		entry.No.Checks = []*core.Expr{first, call}
		q.Inputs = []string{list, element}
		q.Results = []string{"bool"}
		q.Slots = []string{"int", "int"}
		q.Entry = advance(start, length)
		needle := &core.Expr{Op: "arg", Type: element, ID: 1}
		step.Yes = &core.Node{Kind: "branch", Checks: []*core.Expr{load}, Cond: expr("==", "bool", load, needle), Yes: result(truth), No: advance(index, saved)}
		step.No = result(constant("bool", "false"))
	}
	return p
}
