package parsefloat

import (
	"math"
	"testing"
)

// Successful parsing implies neither finiteness nor a clear sign bit.
func TestSpecialValues(t *testing.T) {
	if Failed("NaN") || !Missing("NaN") || Finite("NaN") || Two("NaN") {
		t.Fatal("NaN is a successful parse and compares unequal to itself")
	}
	if Failed("+Inf") || !Infinite("+Inf") || Finite("+Inf") || UseError("+Inf") != 0 {
		t.Fatal("infinity literal")
	}
	if !Infinite("1e309") || UseError("1e309") != 1 || UseError("1e309x") != 2 {
		t.Fatal("range and syntax errors")
	}
	if Failed("-0") || !Negative("-0") || !Fraction("-0") || Bits("-0") != math.Float64bits(math.Copysign(0, -1)) {
		t.Fatal("negative zero passes a nonnegative comparison")
	}
}

// A saved result retains the first call's error. A closure reading the
// variable after reassignment sees the second one.
func TestCalls(t *testing.T) {
	if !Copy("bad", "0") || Capture("bad", "0") || Change("bad", "0") || !Partial("bad", "0") {
		t.Fatal("syntax error first")
	}
	if !Copy("0", "bad") || !Capture("0", "bad") || !Change("0", "bad") || Partial("0", "bad") {
		t.Fatal("syntax error second")
	}
	if !Choose("bad", "-1") || !Reassign("0", "-1") || Reassign("bad", "-1") {
		t.Fatal("conditional second call")
	}
}
