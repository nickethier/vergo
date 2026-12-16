package main

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestTripleEvidence(t *testing.T) {
	p, err := core.Load("../../testdata/conformance/m36_pointers", ".", "Select")
	if err != nil {
		t.Fatal(err)
	}
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.MemoryTriple || !validReceiverTree(abi) {
		t.Fatalf("triple boundary: %v", err)
	}
	plan := renderedInterfaces{Functions: []core.RenderInterface{abi}}
	if _, err := renderingDigest(plan, nil, "", ""); err == nil {
		t.Fatal("missing identity assumption")
	}
	if _, err := renderingDigest(plan, core.ModelAssumptions([]*core.Program{p}), "", ""); err != nil {
		t.Fatal(err)
	}
	abi.Results[3].GoType = "record:other.Cell"
	if validReceiverTree(abi) {
		t.Fatal("accepted unrelated third snapshot")
	}
}
