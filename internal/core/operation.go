package core

import "strings"

// A check records an operation at its SSA evaluation point, even when a
// constant operand proves it safe or the result is discarded. Whether that
// check can fail is a separate question from whether it must be recorded.
type checkKind uint8

const (
	noCheck checkKind = iota
	checkInt
	checkDivisor
	checkShift
	checkSubstring
	checkRead
	checkWrite
	checkCall
	checkAlloc
	checkWindow
	checkHead
	checkExtend
	checkMake
	checkTruncate
	checkAppend // Never fails. It keeps an append whose result is unused.
)

// operationCheck expects a well-typed expression. The executable and quoted
// emitters independently implement the corresponding runtime guards.
func operationCheck(e *Expr) checkKind {
	switch e.Op {
	case "+", "-", "*":
		if e.Type == "int" {
			return checkInt
		}
	case "/", "%":
		return checkDivisor
	case "<<", ">>":
		count := e.Args[1]
		if goInteger(count.Type, 64).signed && (count.Op != "const" || strings.HasPrefix(count.Value, "-")) {
			return checkShift
		}
	case "substring":
		return checkSubstring
	case "read":
		return checkRead
	case "store", "put":
		return checkWrite
	case "call":
		return checkCall
	case "alloc":
		return checkAlloc
	case "window":
		return checkWindow
	case "head":
		return checkHead
	case "extend":
		return checkExtend
	case "make":
		return checkMake
	case "truncate":
		return checkTruncate
	case "append":
		return checkAppend
	}
	return noCheck
}

func storageCheckKind(e *Expr) checkKind {
	switch kind := operationCheck(e); kind {
	case checkAlloc, checkWindow, checkHead, checkExtend, checkInt, checkRead, checkWrite:
		return kind
	}
	return noCheck
}

func checkedArithmetic(e *Expr) bool {
	kind := operationCheck(e)
	return kind == checkDivisor || kind == checkInt
}

func signedShiftCheck(e *Expr) bool { return operationCheck(e) == checkShift }

func divisionCheck(e *Expr) bool {
	return operationCheck(e) == checkDivisor && (e.Args[1].Op != "const" || e.Args[1].Value == "0")
}

// localCheckMayPanic excludes callee effects (handled by the call graph)
// and adapter-specific representability guards, which are model restrictions.
func (op operation) localCheckMayPanic() bool {
	switch op.check {
	case checkRead, checkWrite, checkSubstring, checkHead, checkWindow, checkAlloc, checkExtend, checkMake, checkTruncate:
		return true
	case checkShift:
		_, safe := smallBound(op.unit, op.Args[1])
		return !safe
	case checkDivisor:
		return divisionCheck(op.Expr)
	}
	return false
}

// Preserve IR identity even for types with identical machine layouts.
// The target is always the program's target, never the verifier host.
type semanticType struct {
	id string
	integerDomain
}

func (p *Program) resolveType(id string) semanticType {
	return semanticType{id, goInteger(id, p.Bits)}
}

// A typed view over one checked SSA operation. Operands are resolved on
// demand so calls and records need no arity limit or second operand list.
// A site identifies a call or mutable store within this unit and visit.
// Other partial operations are ordered by their position in Node.Checks.
type operation struct {
	*Expr
	unit   *Program
	result semanticType
	check  checkKind
	site   int // -1 for operations without identity, zero is a real site
}

func (p *Program) operation(e *Expr) operation {
	op := operation{e, p, p.resolveType(e.Type), operationCheck(e), -1}
	if e.needsSite() {
		op.site = e.Site
	}
	return op
}

func (op operation) operand(i int) binding {
	x := op.Args[i]
	switch x.Op {
	case "arg":
		return op.unit.signature().input(x.ID)
	case "slot":
		return op.unit.signature().slot(x.ID)
	default:
		return binding{semanticType: op.unit.resolveType(x.Type)}
	}
}
