package main

import (
	"encoding/json"
	"os"
	"strings"
	"testing"
)

func TestTemporalIncompleteNoReceipt(t *testing.T) {
	root := t.TempDir()
	t.Chdir(root)
	writeModuleFile(t, root, "go.mod", "module sample.test\n")
	// The model has states without end, so that only the timeout stops the search.
	writeModuleFile(t, root, "counter.qnt", "module counter {\n  var n: int\n  action init = n' = 0\n  action step = n' = n + 1\n  temporal progress = eventually(n < 0)\n}\n")
	var buf strings.Builder
	args := []string{"temporal", "-spec", "counter.qnt", "-property", "progress", "-timeout", "1s"}
	if err := run(args, &buf); err == nil || !strings.Contains(buf.String(), "progress = eventually(n < 0)") || !strings.Contains(buf.String(), "incomplete") {
		t.Fatalf("%s: %v", buf.String(), err)
	}
	buf.Reset()
	if err := run(append(args, "--json"), &buf); err == nil {
		t.Fatal("accepted incomplete diagnostic")
	}
	var out struct {
		Status string
		Result temporalReport
	}
	if err := json.Unmarshal([]byte(buf.String()), &out); err != nil || out.Status != "error" || out.Result.Status != "incomplete" || out.Result.Timeout != "1s" || out.Result.Scope != temporalScope || out.Result.Formula != "eventually(n < 0)" {
		t.Fatalf("%s: %v", buf.String(), err)
	}
	if _, err := os.Stat(".vergo"); !os.IsNotExist(err) {
		t.Fatalf("unexpected evidence directory: %v", err)
	}
}
