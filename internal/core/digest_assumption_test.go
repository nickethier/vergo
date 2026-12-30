package core

import (
	"slices"
	"strings"
	"testing"
)

// A report names the assumption about checksums where a proof uses it.
func TestReportNamesDigestAssumption(t *testing.T) {
	out := map[string]string{}
	(&Program{Erased: erasedDigest}).erasedAssumptions(out, "p.RuleKey")
	var r RuleAssumptions
	for _, a := range out {
		r.Add("p.RuleKey", []string{a}, nil)
	}
	if lines := r.Lines(); !slices.ContainsFunc(lines, func(l string) bool { return strings.HasPrefix(l, "The SHA-256 checksums") }) {
		t.Errorf("the report has only %q", lines)
	}
}
