package core

import (
	"fmt"
	"slices"
	"strings"
)

// Traverse the validated operands independently of the executable emitter.
// The two paths share Lean's storage primitives, including the growth policy.
func quoteStorageExpr(names []string, e *Expr) string {
	var fn string
	switch e.Op {
	case "arg":
		return fmt.Sprintf("(Vergo.Expr.val (Storage.borrow %s %d))", names[e.ID], e.ID+1)
	case "slot":
		return fmt.Sprintf("(Vergo.Expr.val (slots[%d]!))", e.ID)
	case "const":
		if e.Type == "bool" {
			return "(Vergo.Expr.val " + e.Value + ")"
		}
		return "(Vergo.Expr.val (" + e.Value + " : Nat))"
	case "head", "len", "cap":
		return "(Vergo.Expr.unary Storage." + e.Op + " " + quoteStorageExpr(names, e.Args[0]) + ")"
	case "+":
		fn = "(Storage.add storageLimit)"
	case "<":
		fn = "Storage.lt"
		if e.Args[0].Type == "int" {
			fn = "(Storage.signedLt storageLimit)"
		}
	case ">":
		fn = "Storage.gt"
		if e.Args[0].Type == "int" {
			fn = "(Storage.signedGt storageLimit)"
		}
	case "==":
		fn = "Storage.eq"
	case "!=":
		fn = "Storage.ne"
	case "extend":
		fn = "(Storage.extend grow)"
	case "read", "store", "window", "alloc", "copyAt", "refresh", "copied", "observe", "clearSpare":
		fn = "Storage." + e.Op
	default:
		panic("unvalidated storage expression")
	}
	out := "(Vergo.Expr.binary " + fn + " " + quoteStorageExpr(names, e.Args[0]) + " " + quoteStorageExpr(names, e.Args[1]) + ")"
	for _, x := range e.Args[2:] {
		out = "(Vergo.Expr.binary (fun f x => f x) " + out + " " + quoteStorageExpr(names, x) + ")"
	}
	return out
}

func storageValue(names []string, e *Expr) string {
	return par("Vergo.value " + quoteStorageExpr(names, e))
}

func quoteStorageCheck(names []string, e *Expr) string {
	arg := func(i int) string { return storageValue(names, e.Args[i]) }
	switch e.Op {
	case "alloc":
		return fmt.Sprintf("%[1]s ≤ %[2]s ∧ %[2]s < storageLimit", arg(0), arg(1))
	case "read", "store":
		return arg(1) + " < Storage.len " + arg(0)
	case "head":
		return "0 < Storage.len " + arg(0)
	case "window":
		return fmt.Sprintf("%[1]s ≤ %[2]s ∧ %[2]s ≤ %[3]s ∧ %[3]s ≤ Storage.cap %[4]s", arg(1), arg(2), arg(3), arg(0))
	case "extend":
		return fmt.Sprintf("Storage.len %s + Storage.len %s < storageLimit", arg(0), arg(1))
	default:
		panic("unvalidated storage check")
	}
}

func quoteStorageNode(names []string, n *Node) string {
	var code string
	switch n.Kind {
	case "return":
		code = quoteYield("(some (.inl " + storageValue(names, n.Values[0]) + "))")
	case "next":
		values := make([]string, len(n.Values))
		for i, x := range n.Values {
			values[i] = storageValue(names, x)
		}
		code = quoteYield("(some (.inr [" + strings.Join(values, ", ") + "]))")
	case "branch":
		code = quoteChoice(storageValue(names, n.Cond)+" = true", quoteStorageNode(names, n.Yes), quoteStorageNode(names, n.No))
	}
	for _, x := range slices.Backward(n.Checks) {
		if storageCheckKind(x) == checkInt {
			continue
		}
		code = quoteChoice(quoteStorageCheck(names, x), code, quoteYield("none"))
	}
	return code
}

func interpretStorage(names []string, n *Node) string {
	return "Vergo.eval (α := Storage.Edge) " + quoteStorageNode(names, n)
}
