package main

import (
	"bytes"
	"encoding/json"
	"slices"
	"strings"
	"testing"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/modpilot"
)

func TestContractStatus(t *testing.T) {
	t.Setenv("GOWORK", "") // Resolve pkg/contract through the repository workspace.
	const pattern = "../../internal/condition/testdata/summary"
	args := []string{"status", "--contracts", "--json", pattern, "--tests", "--tags", "demo,fast", "--platform", "linux/amd64"}
	var out bytes.Buffer
	if err := run(args, &out); err != nil {
		t.Fatalf("%v: %s", err, &out)
	}
	var response struct {
		Command, Status string
		Result          modpilot.Report
	}
	if err := json.Unmarshal(out.Bytes(), &response); err != nil {
		t.Fatal(err)
	}
	r := response.Result
	if response.Command != "status" || response.Status != "ok" || r.State != "inventoried" || r.Implementations.State != "planned" || r.Callers.State != "planned" {
		t.Fatalf("unexpected status response %s", &out)
	}
	if !slices.Equal(r.Scope.Patterns, []string{pattern}) || !r.Scope.Tests || r.Scope.GOOS != "linux" || r.Scope.GOARCH != "amd64" || !slices.Equal(r.Scope.Tags, []string{"demo", "fast"}) {
		t.Fatalf("selection changed: %+v", r.Scope)
	}
	if len(r.Declarations) != 3 || len(r.Domains) != 3 || len(r.Inventory.Sites) != 3 || len(r.Obligations) == 0 {
		t.Fatalf("incomplete inventory: %s", &out)
	}
	out.Reset()
	if err := run([]string{"status", "--contracts", pattern}, &out); err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{"inventoried", "Discovery", "Implementations", "Callers", "entry assumptions", "requires.1", "ensures.1", "witnessed", "External boundary", "path flag", "Obligation", "No production receipts"} {
		if !strings.Contains(out.String(), part) {
			t.Errorf("missing %q in %s", part, &out)
		}
	}
}

func TestContractArguments(t *testing.T) {
	req, err := contractRequest("verify", []string{"--summaries", "./a", "--tags=alpha", "./b", "--tags=beta"})
	if err != nil || !req.Summaries || !slices.Equal(req.Scope.Patterns, []string{"./a", "./b"}) || !slices.Equal(req.Scope.Tags, []string{"alpha", "beta"}) {
		t.Fatalf("%+v, %v", req, err)
	}
	for _, args := range [][]string{
		{"try", "--contracts"},
		{"try", "--contracts", "--suggest", "."},
		{"verify", "--contracts", "--suggest", "."},
		{"status", "--contracts", "--summaries", "."},
		{"try", "--contracts", "--summaries", "."},
		{"verify", "--contracts", "--platform", "linux", "."},
		{"status", "--contracts", "--tags=a,,b", "."},
		{"try", "--contracts", "--run", "RuleThing", "."},
		{"verify", "--contracts", "file.go"},
		{"verify", "--contracts", "--full", "."},
	} {
		var out bytes.Buffer
		err := run(append(args, "--json"), &out)
		var r moduleResponse
		if err == nil || json.Unmarshal(out.Bytes(), &r) != nil || r.Status != "error" || r.Error == nil || r.Error.Code != "invalid_arguments" {
			t.Errorf("accepted or misreported %v: %v, %s", args, err, &out)
		}
	}
}

func TestContractFailure(t *testing.T) {
	t.Setenv("GOWORK", "") // Resolve pkg/contract through the repository workspace.
	var out bytes.Buffer
	err := run([]string{"status", "--contracts", "../../pkg/contract", "--json"}, &out)
	var r moduleResponse
	if err == nil || json.Unmarshal(out.Bytes(), &r) != nil || r.Status != "error" || r.Error == nil || r.Error.Code != "contracts_invalid" {
		t.Fatalf("empty discovery: %v, %s", err, &out)
	}

	report := modpilot.Report{Mode: "try", State: "violation", Violations: []mc.Replay{{Clause: "requires.1", Inputs: []uint64{1, 0}, Arguments: []uint64{0, 1}}}}
	if text := contractText(report); !strings.Contains(text, "requires.1  inputs [1 0]  arguments [0 1]") {
		t.Fatal(text)
	}
	report = modpilot.Report{Mode: "summaries", SummaryCalls: 2, SummaryClaims: 4, Obligations: []mc.Root{{Kind: mc.Caller}}}
	if text := contractText(report); !strings.Contains(text, "2 guarantee bridges  4 claims") || strings.Contains(text, "Obligation") {
		t.Fatal(text)
	}
}

func TestContractsOptIn(t *testing.T) {
	for _, action := range []string{"try", "verify", "status"} {
		var out bytes.Buffer
		if err := run([]string{action, "--help", "--contracts"}, &out); err != nil || strings.TrimSpace(out.String()) != moduleHelp[action] {
			t.Fatalf("changed default help for %s: %v, %s", action, err, &out)
		}
		out.Reset()
		if err := run([]string{action, "--contracts", "--help"}, &out); err != nil || strings.TrimSpace(out.String()) != contractHelp {
			t.Fatalf("missing contract help for %s: %v, %s", action, err, &out)
		}
	}
}

func TestContractSuggestions(t *testing.T) {
	args := []string{"status", "--contracts", "--suggest", "../../internal/condition/testdata/views"}
	var out bytes.Buffer
	if err := run(append(args, "--json"), &out); err != nil {
		t.Fatalf("%v: %s", err, &out)
	}
	var response struct{ Result modpilot.Report }
	if err := json.Unmarshal(out.Bytes(), &response); err != nil {
		t.Fatal(err)
	}
	r := response.Result
	if r.Mode != "safety" || r.State != "inventoried" || r.Safety.State != "planned" || len(r.Advice) != 6 || len(r.Operations) != 6 || len(r.Declarations) != 0 {
		t.Fatal(r)
	}
	expected := map[string]string{
		"Lookup":  "(i < len(xs))",
		"First":   "(0 < len(xs))",
		"Window":  "((lo <= hi) && (hi <= cap(xs)))",
		"Process": "(len(xs) != 0) ⇒ (0 < len(xs))",
		"Guarded": "(len(xs) != 0) ⇒ (0 < len(xs))",
		"Deref":   "!(p == nil)",
	}
	for _, a := range r.Advice {
		if a.Location == "" || a.Path == "" || a.Condition == "" || a.Condition != expected[a.Target.Name] || a.Domain != mc.Witnessed {
			t.Fatal(a)
		}
		if a.Target.Name == "First" && (len(a.Affected) != 1 || a.Affected[0].Caller.Name != "Process") {
			t.Fatalf("missing affected caller: %+v", a)
		}
		delete(expected, a.Target.Name)
	}
	out.Reset()
	if err := run(args, &out); err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"Review only", "Affected caller", "views.Process", "Review existing guards", "Domain witnessed", "No production receipts"} {
		if !strings.Contains(out.String(), s) {
			t.Fatalf("missing %q in %s", s, &out)
		}
	}
}
