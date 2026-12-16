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
	case "store":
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
	}
	return noCheck
}

func storageCheckKind(e *Expr) checkKind {
	switch kind := operationCheck(e); kind {
	case checkAlloc, checkWindow, checkHead, checkExtend, checkInt:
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
func localCheckMayPanic(p *Program, e *Expr) bool {
	switch operationCheck(e) {
	case checkRead, checkWrite, checkSubstring, checkHead, checkWindow, checkAlloc, checkExtend:
		return true
	case checkShift:
		_, safe := smallBound(p, e.Args[1])
		return !safe
	case checkDivisor:
		return divisionCheck(e)
	}
	return false
}
