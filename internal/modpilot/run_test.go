package modpilot

import (
	mc "github.com/nickethier/vergo/internal/modcontract"
	"testing"
)

func TestPilotControls(t *testing.T) {
	for _, tc := range []struct{ action, path, want string }{
		{"status", "../modcontract/testdata/quota", "inventoried"},
		{"verify", "./testdata/gaps", "incomplete"},
		{"verify", "./testdata/unknown", "unknown"},
		{"verify", "../condition/testdata/modular", "empty"},
		{"verify", "../condition/testdata/modular/partial", "blocked"},
		{"status", "./missing", "invalid"},
	} {
		r := Run(t.Context(), Request{Action: tc.action, Dir: ".", Scope: mc.Selection{Patterns: []string{tc.path}}})
		if r.State != tc.want || r.Success() != (tc.want == "inventoried") {
			t.Errorf("%s: %s want %s: %v %v", tc.path, r.State, tc.want, r.Discovery, r.Implementations)
		}
	}
}
