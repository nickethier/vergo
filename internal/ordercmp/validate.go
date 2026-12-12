package ordercmp

import (
	"fmt"
	"strconv"
)

// Validate enforces the operand sorts, helper boundary, numeral ranges and
// an expansion budget even for hand-built or cyclic IR.
func Validate(p *Program) error {
	if p == nil || p.Bits != 32 && p.Bits != 64 || p.Result != "bool" && p.Result != "int" ||
		(p.Predicate == nil) != (p.Helper == "") {
		return fmt.Errorf("invalid comparison signature")
	}
	budget := 4096
	var visit func(*Expr, string, bool, int) error
	visit = func(e *Expr, want string, helper bool, d int) error {
		budget--
		if e == nil || budget < 0 || d > 128 {
			return fmt.Errorf("missing or oversized expression")
		}
		if (e.Op != "if" && e.Cond != nil) || (e.Op != "const" && e.Op != "arg" && e.Value != "") {
			return fmt.Errorf("unexpected expression fields")
		}
		switch e.Op {
		case "arg":
			if want == "uint64" && e.X == nil && e.Y == nil && (e.Value == "0" || !helper && e.Value == "1") {
				return nil
			}
		case "const":
			if e.X != nil || e.Y != nil {
				break
			}
			switch want {
			case "bool":
				if e.Value == "true" || e.Value == "false" {
					return nil
				}
			case "uint64":
				if n, err := strconv.ParseUint(e.Value, 10, 64); err == nil && strconv.FormatUint(n, 10) == e.Value {
					return nil
				}
			case "int":
				if n, err := strconv.ParseInt(e.Value, 10, p.Bits); err == nil && strconv.FormatInt(n, 10) == e.Value {
					return nil
				}
			}
		case "if":
			if want == "uint64" {
				break
			}
			if err := visit(e.Cond, "bool", helper, d+1); err != nil {
				return err
			}
			if err := visit(e.X, want, helper, d+1); err != nil {
				return err
			}
			return visit(e.Y, want, helper, d+1)
		case "call":
			if want == "bool" && !helper && p.Predicate != nil && e.Y == nil {
				return visit(e.X, "uint64", false, d+1)
			}
		case "==", "!=", "<", "<=", ">", ">=":
			if want != "bool" {
				break
			}
			if err := visit(e.X, "uint64", helper, d+1); err != nil {
				return err
			}
			return visit(e.Y, "uint64", helper, d+1)
		}
		return fmt.Errorf("invalid %s operand for %s", e.Op, want)
	}
	if p.Predicate != nil {
		if err := visit(p.Predicate, "bool", true, 0); err != nil {
			return err
		}
	}
	return visit(p.Body, p.Result, false, 0)
}
