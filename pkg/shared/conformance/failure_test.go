package conformance

import (
	"strings"
	"testing"
)

func TestTupleAsList(t *testing.T) {
	const hint = "Use itf.Tuple in Snapshot"
	set := []FieldValue{{Path: "gone", Code: `["b", "late"]`}, {Path: "gone", Model: `("b", "late")`}}
	field := []FieldValue{{Path: "last", Model: "(1, 2)", Code: "[1, 2]"}}
	other := []FieldValue{{Path: "last", Model: "(1, 2)", Code: "[1, 3]"}}
	for i, tc := range []struct {
		fields []FieldValue
		want   bool
	}{{set, true}, {field, true}, {other, false}} {
		f := Failure{Kind: FailMismatch, Fields: tc.fields}
		if got := strings.Contains(f.Text(nil), hint); got != tc.want {
			t.Errorf("%d: %s", i, f.Text(nil))
		}
	}
}
