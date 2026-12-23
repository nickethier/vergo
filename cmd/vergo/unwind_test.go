package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func TestUnwindEvidence(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "cleanup.go", `package sample
func Cleanup(p *uint64, code uint64) uint64 {
 defer func(){*p++}()
 panic(code)
}
`)
	var human bytes.Buffer
	if err := run([]string{"scan", "--all", "."}, &human); err != nil || !strings.Contains(human.String(), core.UnwindAssumption) {
		t.Fatalf("scan: %s %v", human.String(), err)
	}
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Cleanup", "--name", "cleanup"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	if !strings.Contains(readAuthorTestFile(t, root, r.Contract), core.UnwindAssumption) {
		t.Fatal("missing unwind scaffold assumption")
	}
	plan := r.RenderInterfaces
	if _, err := renderingDigest(plan, nil, "ir", "model"); err == nil {
		t.Fatal("accepted missing unwind assumption")
	}
	plan.Functions[0].Results = plan.Functions[0].Results[:3]
	if _, err := renderingDigest(plan, r.ModelAssumptions, "ir", "model"); err == nil {
		t.Fatal("accepted missing final memory")
	}
}
