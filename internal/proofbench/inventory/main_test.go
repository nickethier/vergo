package main

import (
	"context"
	"errors"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/native"
	"testing"
)

type corrupt struct{}

func (corrupt) Run(_ context.Context, r engine.Request) engine.Attempt {
	a := r.Reply(engine.Native, engine.Candidate, "")
	a.Artifact = &engine.Artifact{Format: native.Format, Bytes: []byte("untrusted")}
	return a
}
func TestAccounting(t *testing.T) {
	r, err := core.Rules("../testdata/scalar", nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	r.Rules = append(r.Rules, core.Rule{Name: "Blocked", Status: core.RuleBlocked}, core.Rule{Name: "Invalid", Status: core.RuleInvalid})
	c, err := measure(t.Context(), r, native.Runner{})
	if err != nil {
		t.Fatal(err)
	}
	if len(c.Rows) != 8 || c.Discovered != 8 || c.Ready != 6 || c.Lowered != 6 || c.Blockers["discovery"] != 2 || c.Outcomes["blocked"] != 2 || c.Outcomes["checked"] != 5 || c.Outcomes["unsupported"] != 0 || c.Outcomes["witness"] != 1 {
		t.Fatalf("%+v", c)
	}
	for _, x := range c.Rows {
		if (x.Outcome == "witness") != (x.Witness != nil) || (x.Outcome == "blocked") != (x.Goal == "") {
			t.Fatal(x)
		}
	}
	if _, err := measure(t.Context(), r, corrupt{}); err == nil {
		t.Fatal("accepted corrupt evidence")
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := measure(ctx, r, native.Runner{}); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	for _, bad := range []core.RuleReport{{}, {Rules: r.Rules, Errors: []core.DiscoveryIssue{{}}}} {
		if _, err := measure(t.Context(), bad, native.Runner{}); err == nil {
			t.Fatal("accepted incomplete discovery")
		}
	}
}

func TestEqualityControls(t *testing.T) {
	r, err := core.Rules("testdata/identity", nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	c, err := measure(t.Context(), r, native.Runner{})
	if err != nil {
		t.Fatal(err)
	}
	if c.Lowered != 4 || c.Outcomes["checked"] != 3 || c.Outcomes["witness"] != 1 {
		t.Fatal(c)
	}
	for _, x := range c.Rows {
		if (x.Name == "RuleBad") != (x.Witness != nil) {
			t.Fatal(x)
		}
	}
}
