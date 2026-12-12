package qb_test

import (
	"testing"

	"github.com/nickethier/vergo/research/quint/tracks/qb-trace-validation/traceval"
)

// rounds is how many independent concurrent attempts each trace contains.
// A seeded race only has to manifest once to make the whole trace invalid.
const rounds = 32

// expect validates tr against spec and requires the verdict to equal permitted.
func expect(t *testing.T, tr *traceval.Trace, spec string, permitted bool) {
	t.Helper()
	v := tr.Check(t, spec)
	t.Logf("quint: ops=%d permitted=%v elapsed=%s", v.Ops, v.Permitted, v.Elapsed.Round(10e6))
	if v.Detail != "" {
		t.Logf("diagnosis: %s", v.Detail)
	}
	if v.Permitted != permitted {
		t.Fatalf("Quint permitted trace = %v, want %v", v.Permitted, permitted)
	}
}
