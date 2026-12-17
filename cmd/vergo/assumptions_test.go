package main

import (
	"bytes"
	"encoding/json"
	"maps"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
)

func TestAccessAssumptionsAcrossReports(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeAuthorTestFile(t, root, "access.go", `package example
import (
 "errors"
 "strconv"
)
func Read(xs []uint64, i int) uint64 { _ = errors.New(strconv.Itoa(i)); return xs[i] }
`)
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	added, _, err := addModule(root, []string{".:Read", "--name", "read"})
	if err != nil {
		t.Fatal(err)
	}
	scaffold := readAuthorTestFile(t, root, added.(*authorReport).Contract)
	item, explain, err := explainModule(root, []string{"read"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	var out bytes.Buffer
	if err := run([]string{"obligations", "-profile", "auto", "-func", "Read", "-contract", r.Contract}, &out); err != nil {
		t.Fatal(err)
	}
	raw := out.Bytes()
	var engine engineResult
	if err := json.Unmarshal(raw, &engine); err != nil {
		t.Fatal(err)
	}
	if !maps.Equal(engine.ModelAssumptions, r.ModelAssumptions) || len(r.ModelAssumptions) < 4 {
		t.Fatalf("incomplete JSON %s", raw)
	}
	summary := verificationSummary(verificationReport{Checks: []verificationCheck{{Report: raw}}}, false)
	for _, line := range r.ModelAssumptions {
		for name, output := range map[string]string{"explain": explain, "scaffold": scaffold, "summary": summary} {
			if strings.Count(output, line) != 1 {
				t.Errorf("%s must include %q once, got %s", name, line, output)
			}
		}
	}
}
