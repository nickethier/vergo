package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestQuintFromFieldReceipt(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "shared/address.qnt", `module address { pure val source = "a" }`)
	writeModuleFile(t, root, "spec/wire.qnt", `module wire {
   import address as peer
     from "../shared/address"
   pure val packet = { from: peer::source, to: "b" }
 }`)
	writeModuleFile(t, root, "spec/main.qnt", `module main {
   import wire.* from "./wire"
   var m: { from: str, to: str }
   action init = m' = packet
   action step = m' = m
   val distinct = m.from != m.to
   val delivered = m.to == "b"
 }`)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: wire-safety
    engine: quint
    spec: spec/main.qnt
    module: main
    invariant: distinct
    observations: [delivered]
    samples: 2
    max_steps: 2
`)
	moduleJSON(t, "", "verify")
	c := findCheck(t, checkReport(t, moduleJSON(t, "", "status")), "wire-safety")
	if c.Freshness != "fresh" || c.ClaimTier != "simulated" || c.Inputs.Files["shared/address.qnt"] == "" {
		t.Fatalf("missing transitive input: %+v", c)
	}
	writeModuleFile(t, root, "shared/address.qnt", `module address { pure val source = "b" }`)
	c = findCheck(t, checkReport(t, moduleJSON(t, "evidence_incomplete", "status")), "wire-safety")
	if c.Freshness != "stale" || c.ClaimTier != "" {
		t.Fatalf("after transitive edit: %+v", c)
	}
}

func TestQuintTransitiveImportOutsideModule(t *testing.T) {
	parent := t.TempDir()
	root := filepath.Join(parent, "project")
	writeModuleFile(t, parent, "base.qnt", baseQnt)
	writeModuleFile(t, root, "main.qnt", `module main { import wire.* from "./wire" }`)
	check := func(t *testing.T, stem string) {
		t.Helper()
		writeModuleFile(t, root, "wire.qnt", `module wire { import base.* from "`+stem+`" }`)
		if _, _, err := specClosureFiles(root, "main.qnt"); err == nil || !strings.Contains(err.Error(), "outside the Go module") {
			t.Fatalf("import %s: %v", stem, err)
		}
	}
	check(t, "../base")
	t.Run("symlink", func(t *testing.T) {
		if err := os.Symlink(filepath.Join(parent, "base.qnt"), filepath.Join(root, "base.qnt")); err != nil {
			t.Skip(err)
		}
		check(t, "./base")
	})
}
