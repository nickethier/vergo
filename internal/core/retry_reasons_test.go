package core

import (
	"errors"
	"fmt"
	"go/token"
	"testing"
)

// The outer instruction owns the public diagnostic. The inner one decides
// whether another lowering can help, even through wrapping and a callee.
func TestMapRetryReasons(t *testing.T) {
	for _, tc := range []struct {
		cause                       error
		local, order, field, shared bool
	}{
		{errMapRange, true, true, false, false},
		{errCalleeRange, false, true, false, false},
		{errLoopMap, true, true, false, false},
		{errMapField, false, false, true, false},
		{errMapTarget, false, false, true, false},
		{errSharedMap, false, false, false, true},
		{errLocalMap, true, false, false, false},
		{errMapChanged, false, false, false, false},
	} {
		t.Run(tc.cause.Error(), func(t *testing.T) {
			call := &instructionError{code: "unsupported_callee", position: token.Position{Filename: "caller.go", Line: 17, Column: 3}, message: "call"}
			op := &instructionError{code: "unsupported_operation", message: "new diagnostic", position: token.Position{Filename: "renamed.go"}}
			err := fmt.Errorf("%w: %w", call, fmt.Errorf("helper: %w", op.because(tc.cause)))
			if localMapOrder(err) != tc.local || sharedMapOrder(err) != tc.order || stopsAtInterface(err) != tc.field || refusesHeldMap(err) != tc.shared {
				t.Fatalf("wrong retry for %v", err)
			}
			var first *instructionError
			if !errors.As(err, &first) || first != call || !errors.Is(err, tc.cause) {
				t.Fatalf("lost call or reason: %v", err)
			}
		})
	}
	for _, text := range []string{rangeTwice, rangeOther, rangeInCallee, "unsupported loop map payload", "unsupported local map type", writesOtherMap, "field X of type map[int]int is not modeled", sharedHeldMap, sameHeldMaps} {
		for _, err := range []error{errors.New(text), &instructionError{position: token.Position{Filename: text + ".go"}, message: "unrelated"}} {
			if localMapOrder(err) || sharedMapOrder(err) || stopsAtInterface(err) || refusesHeldMap(err) {
				t.Errorf("text alone selected a map retry: %v", err)
			}
		}
	}
}

func TestMapRefusalCauses(t *testing.T) {
	for name, reason := range map[string]error{
		"Later": errMapChanged, "LaterInCall": errMapChanged, "Stamp": errMapTarget,
		"LabelInList": errSharedMap, "Total": errMapRange, "Tree.Leaf": errMapField,
	} {
		_, err := Load("../../testdata/conformance/m79_map_fields", ".", name)
		if !errors.Is(err, reason) {
			t.Errorf("%s: got %v, want cause %v", name, err, reason)
		}
	}
}

func TestCrashReason(t *testing.T) {
	var p *Program
	var err error
	func() {
		defer blockCrash(&p, &err)
		panic(rangeTwice)
	}()
	s := new(search)
	if !errors.Is(err, errCompilerCrash) || !s.stuckAt(err, "") || sharedMapOrder(err) {
		t.Fatalf("misclassified crash: %v", err)
	}
	if s.stuckAt(errors.New(err.Error()), "") {
		t.Fatal("an ordinary diagnostic was treated as a crash")
	}
}

func TestRetryCausesIgnoreDiagnostics(t *testing.T) {
	for _, tc := range []struct {
		cause error
		match func(error) bool
		old   string
	}{
		{errBorrow, retryBorrow, "unsupported receiver use"},
		{errStoreAddress, retryBorrow, "unsupported local storage or address use"},
		{errStore, retryWrites, "store to read-only slice"},
		{errLoopValue, retryWrites, "unsupported live value at loop header"},
		{errSharedSlice, retryWrites, "something else may reach"},
		{errElementAppend, retryBorrow, "something else may reach"},
		{errLimit, tooLargeModel, "excessive path expansion"},
		{errNilSlice, asksNil, nilSlice},
		{errNilMap, asksNil, nilMap},
		{errMessage, asksText, noMessage},
		{errHandover, saysHandedOver, handsPointer},
	} {
		outer := &instructionError{code: "unsupported_callee", position: token.Position{Filename: tc.old + ".go", Line: 3}, message: tc.old}
		if tc.match(outer) {
			t.Errorf("retried on diagnostic %q", tc.old)
		}
		inner := (&instructionError{message: "reworded"}).because(errMapType).because(tc.cause)
		wrapped := fmt.Errorf("%w: %w", outer, inner)
		var first *instructionError
		if !tc.match(wrapped) || !errors.Is(wrapped, errMapType) || !errors.As(wrapped, &first) || first != outer {
			t.Errorf("lost reason or location for %v", tc.cause)
		}
	}
}

func TestElementRetryAtRootOnly(t *testing.T) {
	outer := &instructionError{message: "expected a direct collection access"}
	inner := (&instructionError{message: "changed"}).because(errAddress)
	if !stopsAtElement(inner) || stopsAtElement(fmt.Errorf("%w: %w", outer, inner)) {
		t.Fatal("only the root instruction may select the element retry")
	}
}

func TestRetryLocations(t *testing.T) {
	// An unsupported format must allow the model with error messages.
	if _, err := Load("../../testdata/conformance/m100_errors", ".", "Op.Error"); err != nil {
		t.Fatal(err)
	}
	// A global is refused for its mutability, even when its value is a map.
	_, err := Load("../../testdata/conformance/m107_tables", ".", "Inner")
	var first *instructionError
	if !errors.As(err, &first) || first.feature != FeatureGlobal || first.position.Line != 121 || first.code != "unsupported_operation" || errors.Is(err, errMapType) {
		t.Fatalf("lost the original global refusal: %v", err)
	}
}
